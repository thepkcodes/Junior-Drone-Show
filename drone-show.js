/* The whole show is drawn on one canvas. Image pixels are processed locally in this file. */
(() => {
  "use strict";

  const canvas = document.getElementById("show");
  const ctx = canvas.getContext("2d", { alpha: false, desynchronized: true });
  const fileInput = document.getElementById("photo-file");
  const controls = document.getElementById("controls");
  const soundtrack = document.getElementById("soundtrack");
  const TAU = Math.PI * 2;
  // The reference look is a real portrait made only from separate drone lights.
  const FULL_PHOTO_MODE = true;
  const REFERENCE_DRONE_MODE = false;
  const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
  const lerp = (a, b, t) => a + (b - a) * t;
  const smoothstep = (x) => {
    x = clamp(x, 0, 1);
    return x * x * x * (x * (x * 6 - 15) + 10);
  };
  const percentile = (values, p) => {
    if (!values.length) return 0;
    const sorted = values.slice().sort((a, b) => a - b);
    return sorted[Math.min(sorted.length - 1, Math.floor((sorted.length - 1) * p))];
  };
  const random = (lo, hi) => lo + Math.random() * (hi - lo);
  const storage = {
    get(key, fallback) {
      try { const value = localStorage.getItem(key); return value == null ? fallback : value; }
      catch (_) { return fallback; }
    },
    set(key, value) {
      try { localStorage.setItem(key, value); } catch (_) {}
    }
  };

  const query = new URLSearchParams(location.search);
  let name = query.has("name") ? query.get("name") : storage.get("drone-show-name", "Pookiee Babygirl");
  name = String(name || "").trim().slice(0, 24);
  let photoSrc = query.get("photo") || window.PHOTO_SRC || "";
  let sourceImage = null;
  let analysis = null;
  let drones = [];
  let eyeDots = [];
  let skyline = document.createElement("canvas");
  let W = 0, H = 0, DPR = 1, horizon = 0;
  let layout = null;
  let showTime = 0;
  let lastFrame = performance.now();
  let lastActivity = performance.now();
  let soundEnabled = storage.get("drone-show-song-v2", "on") === "on";
  let fireworkTime = 0, nextFireworkAt = 0;
  let rockets = [], sparks = [], flashes = [];
  let droneRadius = 1.4;

  function seededRandom(seed) {
    let state = seed >>> 0;
    return () => {
      state = (state * 1664525 + 1013904223) >>> 0;
      return state / 4294967296;
    };
  }

  function canvasFromImage(img, crop) {
    const out = document.createElement("canvas");
    const ratio = 360 / (crop ? crop.width : img.naturalWidth);
    const w = 360;
    const h = Math.max(1, Math.round((crop ? crop.height : img.naturalHeight) * ratio));
    out.width = w;
    out.height = h;
    const c = out.getContext("2d", { willReadFrequently: true });
    if (crop) c.drawImage(img, crop.x, crop.y, crop.width, crop.height, 0, 0, w, h);
    else c.drawImage(img, 0, 0, w, h);
    return out;
  }

  function collectBackgroundSamples(data, w, h) {
    const samples = [];
    const used = new Uint8Array(w * h);
    const add = (x, y) => {
      const i = y * w + x;
      if (used[i]) return;
      used[i] = 1;
      const p = i * 4;
      if (data[p + 3] >= 128) samples.push([data[p], data[p + 1], data[p + 2]]);
    };
    for (let y = 0; y < Math.min(3, h); y++) for (let x = 0; x < w; x++) add(x, y);
    for (let y = 0; y < Math.floor(h * 0.62); y++) {
      for (let x = 0; x < Math.min(3, w); x++) add(x, y);
      for (let x = Math.max(0, w - 3); x < w; x++) add(x, y);
    }
    return samples;
  }

  function learnBackground(samples) {
    const rand = seededRandom(7319);
    if (!samples.length) return { centers: [[0, 0, 0]], active: [true], spread: 0 };
    const centers = [];
    for (let k = 0; k < 4; k++) centers.push(samples[Math.floor(rand() * samples.length)].slice());
    const counts = [0, 0, 0, 0];
    let assignments = new Uint8Array(samples.length);
    for (let pass = 0; pass < 10; pass++) {
      counts.fill(0);
      const sums = [[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]];
      for (let i = 0; i < samples.length; i++) {
        const s = samples[i];
        let best = 0, bestDist = Infinity;
        for (let k = 0; k < 4; k++) {
          const dr = s[0] - centers[k][0], dg = s[1] - centers[k][1], db = s[2] - centers[k][2];
          const d = dr * dr + dg * dg + db * db;
          if (d < bestDist) { bestDist = d; best = k; }
        }
        assignments[i] = best;
        counts[best]++;
        sums[best][0] += s[0]; sums[best][1] += s[1]; sums[best][2] += s[2];
      }
      for (let k = 0; k < 4; k++) {
        if (counts[k]) centers[k] = sums[k].map(v => v / counts[k]);
      }
    }
    const active = counts.map(n => n >= samples.length * 0.1);
    if (!active.some(Boolean)) active[counts.indexOf(Math.max(...counts))] = true;
    const distances = samples.map(s => {
      let d = Infinity;
      for (let k = 0; k < 4; k++) if (active[k]) {
        const dr = s[0] - centers[k][0], dg = s[1] - centers[k][1], db = s[2] - centers[k][2];
        d = Math.min(d, Math.sqrt(dr * dr + dg * dg + db * db));
      }
      return d;
    });
    return { centers, active, spread: percentile(distances, 0.85) };
  }

  function floodBackground(data, w, h, bg, faceScale, protectedOval, toleranceOverride, allowProtectedSeed) {
    const count = w * h;
    const isBackground = new Uint8Array(count);
    const queue = new Int32Array(count);
    const tol = toleranceOverride == null ? clamp(bg.spread * 1.6 + 16, 24, 72) : toleranceOverride;
    const cx = protectedOval ? protectedOval.x : w * 0.5;
    const cy = protectedOval ? protectedOval.y : h * 0.42;
    const rx = protectedOval ? protectedOval.rx : w * 0.13 * faceScale;
    const ry = protectedOval ? protectedOval.ry : h * 0.18 * faceScale;
    const protectedArea = Math.PI * rx * ry;
    let head = 0, tail = 0;
    const allowed = (i) => {
      if (isBackground[i]) return false;
      const x = i % w, y = (i - x) / w;
      if (Math.pow((x - cx) / rx, 2) + Math.pow((y - cy) / ry, 2) < 1) return false;
      const p = i * 4;
      if (data[p + 3] < 128) return true;
      let nearest = Infinity;
      for (let k = 0; k < 4; k++) if (bg.active[k]) {
        const c = bg.centers[k];
        const dr = data[p] - c[0], dg = data[p + 1] - c[1], db = data[p + 2] - c[2];
        nearest = Math.min(nearest, Math.sqrt(dr * dr + dg * dg + db * db));
      }
      return nearest < tol;
    };
    const seed = (i) => {
      if (allowed(i)) { isBackground[i] = 1; queue[tail++] = i; }
    };
    for (let x = 0; x < w; x++) { seed(x); seed((h - 1) * w + x); }
    for (let y = 0; y < h; y++) { seed(y * w); seed(y * w + w - 1); }
    while (head < tail) {
      const i = queue[head++], x = i % w;
      if (x > 0) { const n = i - 1; if (allowed(n)) { isBackground[n] = 1; queue[tail++] = n; } }
      if (x + 1 < w) { const n = i + 1; if (allowed(n)) { isBackground[n] = 1; queue[tail++] = n; } }
      if (i >= w) { const n = i - w; if (allowed(n)) { isBackground[n] = 1; queue[tail++] = n; } }
      if (i + w < count) { const n = i + w; if (allowed(n)) { isBackground[n] = 1; queue[tail++] = n; } }
    }
    const seen = new Uint8Array(count);
    const largest = new Int32Array(count);
    let largestCount = 0;
    for (let i = 0; i < count; i++) {
      if (isBackground[i] || seen[i]) continue;
      let qh = 0, qt = 0;
      queue[qt++] = i; seen[i] = 1;
      while (qh < qt) {
        const at = queue[qh++], x = at % w;
        if (x > 0) { const n = at - 1; if (!isBackground[n] && !seen[n]) { seen[n] = 1; queue[qt++] = n; } }
        if (x + 1 < w) { const n = at + 1; if (!isBackground[n] && !seen[n]) { seen[n] = 1; queue[qt++] = n; } }
        if (at >= w) { const n = at - w; if (!isBackground[n] && !seen[n]) { seen[n] = 1; queue[qt++] = n; } }
        if (at + w < count) { const n = at + w; if (!isBackground[n] && !seen[n]) { seen[n] = 1; queue[qt++] = n; } }
      }
      if (qt > largestCount) { largestCount = qt; largest.set(queue.subarray(0, qt), 0); }
    }
    const mask = new Uint8Array(count);
    const ratio = largestCount / count;
    let touchesBottom = false;
    for (let i = 0; i < largestCount; i++) {
      if (largest[i] >= Math.floor(h * 0.95) * w) { touchesBottom = true; break; }
    }
    // A mask that contains only the protected face seed has not separated the shoulders.
    if (ratio < 0.05 || ratio > 0.92 || (!allowProtectedSeed && largestCount <= protectedArea * 1.2) || !touchesBottom) {
      for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
        const nx = (x - w * 0.5) / (w * 0.34);
        const ny = (y - h * 0.53) / (h * 0.51);
        if (nx * nx + ny * ny < 1) mask[y * w + x] = 1;
      }
      return { mask, ratio, fallback: true };
    }
    for (let i = 0; i < largestCount; i++) mask[largest[i]] = 1;
    return { mask, ratio, fallback: false };
  }

  function makeShouldersFallback(w, h, face) {
    const mask = new Uint8Array(w * h);
    const cx = face.x;
    const headCenterY = face.y + face.height * 0.1;
    const headRX = Math.min(w * 0.46, Math.max(face.width * 1.3, w * 0.14));
    const headRY = Math.min(h * 0.58, Math.max(face.height * 1.2, h * 0.11));
    const shouldersStart = face.y + face.height * 0.45;
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
        const headX = (x - cx) / headRX, headY = (y - headCenterY) / headRY;
      const inHead = headX * headX + headY * headY < 1;
      let inShoulders = false;
      if (y >= shouldersStart) {
        const grow = smoothstep((y - shouldersStart) / (h * 0.2));
        const halfWidth = lerp(face.width * 0.85, w * 0.46, grow);
        const dx = (x - cx) / Math.max(1, halfWidth);
        const bottom = h * 0.985 - h * 0.06 * dx * dx;
        inShoulders = Math.abs(x - cx) < halfWidth && y < bottom;
      }
      if (inHead || inShoulders) mask[y * w + x] = 1;
    }
    return mask;
  }

  function clipMaskToShoulders(mask, w, h, face) {
    const envelope = makeShouldersFallback(w, h, face);
    for (let i = 0; i < mask.length; i++) if (!envelope[i]) mask[i] = 0;
    return mask;
  }

  function findFace(data, mask, w, h) {
    const total = w * h;
    const brightness = new Float32Array(total);
    const rawSkin = [];
    const upperSubject = [];
    const chroma = [];
    let subjectCount = 0;
    for (let i = 0; i < total; i++) {
      const p = i * 4, r = data[p], g = data[p + 1], b = data[p + 2];
      const y = 0.299 * r + 0.587 * g + 0.114 * b;
      brightness[i] = y / 255;
      if (!mask[i]) continue;
      subjectCount++;
      chroma.push(Math.max(r, g, b) - Math.min(r, g, b));
      const cb = 128 - 0.1687 * r - 0.3313 * g + 0.5 * b;
      const cr = 128 + 0.5 * r - 0.4187 * g - 0.0813 * b;
      if (y > 30 && cr > 136 && cr < 178 && cb > 80 && cb < 132 && r > b) rawSkin.push(i);
      if (i < Math.floor(total * 0.70)) upperSubject.push(brightness[i]);
    }
    const bw = chroma.length ? chroma.reduce((a, b) => a + b, 0) / chroma.length < 16 : false;
    const candidate = new Uint8Array(total);
    if (bw) {
      const threshold = percentile(upperSubject, 0.62);
      for (let i = 0; i < total; i++) if (mask[i] && i < total * 0.70 && brightness[i] > threshold) candidate[i] = 1;
    } else {
      const p90 = percentile(rawSkin.map(i => brightness[i]), 0.90);
      const threshold = 0.55 * p90;
      for (const i of rawSkin) if (brightness[i] > threshold) candidate[i] = 1;
    }
    const visited = new Uint8Array(total);
    const queue = new Int32Array(total);
    const minSize = Math.max(30, Math.ceil(total * 0.0004));
    let best = null, bestScore = -1, subjectTop = h, subjectBottom = 0;
    for (let i = 0; i < total; i++) if (mask[i]) {
      const y = Math.floor(i / w);
      subjectTop = Math.min(subjectTop, y); subjectBottom = Math.max(subjectBottom, y);
    }
    for (let i = 0; i < total; i++) {
      if (!candidate[i] || visited[i]) continue;
      let qh = 0, qt = 0, minX = w, maxX = 0, minY = h, maxY = 0, sumX = 0, sumY = 0;
      queue[qt++] = i; visited[i] = 1;
      while (qh < qt) {
        const at = queue[qh++], x = at % w, y = (at - x) / w;
        minX = Math.min(minX, x); maxX = Math.max(maxX, x); minY = Math.min(minY, y); maxY = Math.max(maxY, y);
        sumX += x; sumY += y;
        const neighbors = [x ? at - 1 : -1, x + 1 < w ? at + 1 : -1, y ? at - w : -1, y + 1 < h ? at + w : -1];
        for (const n of neighbors) if (n >= 0 && candidate[n] && !visited[n]) { visited[n] = 1; queue[qt++] = n; }
      }
      if (qt < minSize) continue;
      const bwid = maxX - minX + 1, bhei = maxY - minY + 1;
      const aspect = bhei / Math.max(1, bwid);
      const shape = aspect >= 0.7 && aspect <= 3 ? 1 : 0.35;
      const fill = qt / (bwid * bhei);
      const fillFactor = fill > 0.4 ? 1 : fill > 0.25 ? 0.6 : 0.3;
      const touches = minX === 0 || minY === 0 || maxX === w - 1 || maxY === h - 1;
      const edgeFactor = touches ? 0.12 : 1;
      const largeFactor = qt > total * 0.25 ? 0.1 : 1;
      const cx = sumX / qt, cy = sumY / qt;
      const centrality = clamp(1 - Math.hypot((cx - w * 0.5) / w, (cy - h * 0.4) / h) * 1.3, 0.08, 1);
      const topCloseness = clamp(1 - (minY - subjectTop) / Math.max(1, (subjectBottom - subjectTop) * 0.72), 0.1, 1);
      const score = Math.sqrt(qt) * shape * fillFactor * edgeFactor * largeFactor * centrality * topCloseness;
      if (score > bestScore) {
        bestScore = score;
        best = { minX, maxX, minY, maxY, cx, cy, points: queue.slice(0, qt) };
      }
    }
    if (!best) {
      const cx = w * 0.5, cy = h * 0.36, fw = w * 0.25, fh = fw * 1.32;
      return { brightness, bw, x: cx, y: cy, width: fw, height: fh, oval: { x: cx, y: cy, rx: fw * 0.53, ry: fh * 0.53 }, blob: null, score: -1 };
    }
    const blobH = best.maxY - best.minY + 1;
    const rowWidths = [];
    for (let y = best.minY; y <= Math.min(best.maxY, best.minY + blobH * 0.45); y++) {
      let lo = w, hi = -1;
      for (const i of best.points) {
        const py = Math.floor(i / w);
        if (py === y) { const x = i % w; lo = Math.min(lo, x); hi = Math.max(hi, x); }
      }
      if (hi >= lo) rowWidths.push(hi - lo + 1);
    }
    const faceW = Math.max(8, percentile(rowWidths, 0.70) || (best.maxX - best.minX + 1));
    const faceH = 1.32 * faceW;
    const x = best.cx;
    const y = best.minY - 0.08 * faceW + faceH * 0.5;
    return { brightness, bw, x, y, width: faceW, height: faceH, oval: { x, y, rx: faceW * 0.53, ry: faceH * 0.53 }, blob: best, score: bestScore };
  }

  function findCentralFallbackFace(data, w, h) {
    // Use central skin pixels when background removal leaves only a small face fragment.
    const colors = [];
    const light = [];
    let chromaSum = 0, pixelCount = 0;
    for (let y = 0; y < Math.min(h, h * 0.7); y++) for (let x = Math.floor(w * 0.2); x < w * 0.8; x++) {
      const p = (y * w + x) * 4;
      const r = data[p], g = data[p + 1], b = data[p + 2];
      const Y = 0.299 * r + 0.587 * g + 0.114 * b;
      const cb = 128 - 0.1687 * r - 0.3313 * g + 0.5 * b;
      const cr = 128 + 0.5 * r - 0.4187 * g - 0.0813 * b;
      const L = Y / 255;
      chromaSum += Math.max(r, g, b) - Math.min(r, g, b);
      pixelCount++;
      light.push({ x, y, L, skin: Y > 30 && cr > 136 && cr < 178 && cb > 80 && cb < 132 && r > b });
    }
    const monochrome = pixelCount ? chromaSum / pixelCount < 16 : false;
    if (monochrome) {
      const upper = light.filter(p => p.y < h * 0.7).map(p => p.L);
      const threshold = percentile(upper, 0.62);
      for (const p of light) if (p.y < h * 0.7 && p.L > threshold) colors.push(p);
    } else {
      const skinBrightness = light.filter(p => p.skin).map(p => p.L);
      const threshold = percentile(skinBrightness, 0.9) * 0.55;
      for (const p of light) if (p.skin && p.L > threshold) colors.push(p);
    }
    if (colors.length < 30) {
      const x = w * 0.5, y = h * 0.32, width = w * 0.32, height = width * 1.32;
      return { x, y, width, height, oval: { x, y, rx: width * 0.53, ry: height * 0.53 }, blob: null, score: -1, count: colors.length };
    }
    const xs = colors.map(p => p.x), ys = colors.map(p => p.y);
    const x = percentile(xs, 0.5), y = percentile(ys, 0.5);
    const width = Math.max(percentile(xs, 0.9) - percentile(xs, 0.1), w * 0.34);
    const height = width * 1.32;
    return { x, y, width, height, oval: { x, y, rx: width * 0.53, ry: height * 0.53 }, blob: { fallback: true }, score: 0, count: colors.length };
  }

  function processImage(img, crop, allowCrop) {
    const small = canvasFromImage(img, crop);
    const c = small.getContext("2d", { willReadFrequently: true });
    const w = small.width, h = small.height;
    const imageData = c.getImageData(0, 0, w, h);
    const data = imageData.data;
    const samples = collectBackgroundSamples(data, w, h);
    const bg = learnBackground(samples);
    // First protect the expected face area, then refine around the face found in that pass.
    const firstSubject = floodBackground(data, w, h, bg, 1);
    let firstFace = findFace(data, firstSubject.mask, w, h);
    if (firstSubject.fallback) {
      // When the edge colors erase the person, find the centered face from the full small photo.
      const wholePhoto = new Uint8Array(w * h);
      wholePhoto.fill(1);
      const globalFace = findFace(data, wholePhoto, w, h);
      if (globalFace.blob && globalFace.score > firstFace.score && globalFace.width >= w * 0.2) firstFace = globalFace;
      else firstFace = findCentralFallbackFace(data, w, h);
    }
    const protectedOval = {
      x: firstFace.x, y: firstFace.y, rx: firstFace.oval.rx * 1.2, ry: firstFace.oval.ry * 1.2
    };
    let refinedSubject = floodBackground(data, w, h, bg, 1.2, protectedOval);
    let recovered = false;
    if (refinedSubject.fallback) {
      // Retry with a tighter color distance so dark hair and clothing do not dissolve into the background.
      const baseTol = clamp(bg.spread * 1.6 + 16, 24, 72);
      const recoveryTol = clamp(Math.min(32, baseTol * 0.5), 24, 72);
      const recovery = floodBackground(data, w, h, bg, 1.2, protectedOval, recoveryTol, true);
      if (!recovery.fallback) { refinedSubject = recovery; recovered = true; }
    }
    let face = refinedSubject.fallback ? firstFace : findFace(data, refinedSubject.mask, w, h);
    const centralFace = findCentralFallbackFace(data, w, h);
    const fragmentFace = !face.blob || face.width < w * 0.2 ||
      Math.abs(face.x - w * 0.5) > w * 0.18 || face.y > h * 0.58;
    if ((firstSubject.fallback || refinedSubject.fallback || fragmentFace) &&
        centralFace.count >= Math.max(30, w * h * 0.04)) {
      face = centralFace;
    }
    let subject;
    if (refinedSubject.fallback) {
      subject = { mask: makeShouldersFallback(w, h, face), fallback: true, ratio: refinedSubject.ratio };
    } else {
      const mask = recovered && firstSubject.fallback
        ? clipMaskToShoulders(refinedSubject.mask, w, h, face)
        : refinedSubject.mask;
      subject = Object.assign({}, refinedSubject, { mask });
    }
    if (FULL_PHOTO_MODE) {
      // Keep every visible source pixel, while transparent pixels remain empty sky.
      const allPixels = new Uint8Array(w * h);
      let visiblePixels = 0;
      for (let i = 0; i < allPixels.length; i++) {
        if (data[i * 4 + 3] >= 128) { allPixels[i] = 1; visiblePixels++; }
      }
      const photoFace = findFace(data, allPixels, w, h);
      const centerFace = findCentralFallbackFace(data, w, h);
      face = photoFace.blob && photoFace.width >= w * 0.2
        ? photoFace
        : centerFace.count >= w * h * 0.04 ? centerFace : photoFace;
      subject = { mask: allPixels, fallback: false, ratio: visiblePixels / Math.max(1, w * h) };
    }
    if (!FULL_PHOTO_MODE && allowCrop && face.blob && (face.height < h * 0.24 || face.width < w * 0.26)) {
      const sourceW = crop ? crop.width : img.naturalWidth;
      const sourceH = crop ? crop.height : img.naturalHeight;
      const ratioX = sourceW / w, ratioY = sourceH / h;
      const fw = face.width * ratioX, fh = face.height * ratioY;
      const cx = face.x * ratioX, cy = face.y * ratioY;
      const cw = Math.min(sourceW, fw * 3.6), ch = Math.min(sourceH, fh * 3.3);
      const baseX = crop ? crop.x : 0, baseY = crop ? crop.y : 0;
      const x = clamp(baseX + cx - cw * 0.5, 0, img.naturalWidth - cw);
      const y = clamp(baseY + cy - fh * 0.75, 0, img.naturalHeight - ch);
      return processImage(img, { x, y, width: cw, height: ch }, false);
    }

    const total = w * h;
    const subjectLuma = [];
    const faceLuma = [];
    for (let i = 0; i < total; i++) if (subject.mask[i]) {
      const p = i * 4;
      const l = (0.299 * data[p] + 0.587 * data[p + 1] + 0.114 * data[p + 2]) / 255;
      subjectLuma.push(l);
      const x = i % w, y = (i - x) / w;
      if (Math.pow((x - face.x) / Math.max(1, face.width * 0.25), 2) + Math.pow((y - face.y) / Math.max(1, face.height * 0.25), 2) < 1) faceLuma.push(l);
    }
    const low = percentile(subjectLuma, 0.02), high = percentile(subjectLuma, 0.985);
    const range = Math.max(0.001, high - low);
    const stretchedFace = faceLuma.map(v => clamp((v - low) / range, 0, 1));
    const face60 = percentile(stretchedFace, 0.60);
    const gamma = face60 > 0.001 ? Math.log(0.66) / Math.log(clamp(face60, 0.001, 0.999)) : 1;
    const brightness = new Float32Array(total);
    for (let i = 0; i < total; i++) {
      if (!subject.mask[i]) continue;
      const p = i * 4;
      const oldL = (0.299 * data[p] + 0.587 * data[p + 1] + 0.114 * data[p + 2]) / 255;
      const stretched = clamp((oldL - low) / range, 0, 1);
      const nextL = Math.pow(stretched, gamma);
      const factor = oldL > 0.0001 ? nextL / oldL : 0;
      data[p] = Math.round(clamp(data[p] * factor, 0, 255));
      data[p + 1] = Math.round(clamp(data[p + 1] * factor, 0, 255));
      data[p + 2] = Math.round(clamp(data[p + 2] * factor, 0, 255));
      brightness[i] = nextL;
    }

    const faceColors = [0, 0, 0], centerColors = [0, 0, 0];
    let faceCount = 0, colorCount = 0;
    for (let i = 0; i < total; i++) {
      if (!subject.mask[i]) continue;
      const x = i % w, y = (i - x) / w;
      const inFace = Math.pow((x - face.x) / Math.max(1, face.width * 0.25), 2) + Math.pow((y - face.y) / Math.max(1, face.height * 0.25), 2) < 1;
      if (inFace) {
        const p = i * 4;
        faceColors[0] += data[p]; faceColors[1] += data[p + 1]; faceColors[2] += data[p + 2]; faceCount++;
      }
      if (Math.pow((x - face.x) / Math.max(1, face.width * 0.25), 2) + Math.pow((y - face.y) / Math.max(1, face.height * 0.25), 2) < 1) {
        const p = i * 4;
        centerColors[0] += data[p]; centerColors[1] += data[p + 1]; centerColors[2] += data[p + 2]; colorCount++;
      }
    }
    if (!faceCount) faceCount = 1;
    if (!colorCount) colorCount = faceCount;
    const avgFace = faceColors.map(v => v / faceCount);
    const avgSkin = centerColors.map(v => v / colorCount);
    let faceBrightness = percentile(faceLuma.map(v => Math.pow(clamp((v - low) / range, 0, 1), gamma)), 0.60);
    const FACE_L = Math.max(0.3, faceBrightness || 0);
    const skin = new Uint8Array(total);
    const bust = new Uint8Array(total);
    const densityMask = FULL_PHOTO_MODE
      ? (refinedSubject.fallback ? makeShouldersFallback(w, h, face) : refinedSubject.mask)
      : subject.mask;
    let skinArea = 0;
    const oval = face.oval;
    for (let i = 0; i < total; i++) {
      if (!subject.mask[i]) continue;
      const x = i % w, y = (i - x) / w;
      const p = i * 4;
      const dr = data[p] - avgFace[0], dg = data[p + 1] - avgFace[1], db = data[p + 2] - avgFace[2];
      const inSkin = Math.sqrt(dr * dr + dg * dg + db * db) < 62 && brightness[i] > 0.6 * FACE_L;
      if (inSkin) skin[i] = 1;
      const dx = (x - face.x) / Math.max(1, w * 0.5);
      const bottom = h * 0.985 - h * 0.06 * dx * dx;
      if (FULL_PHOTO_MODE || y < bottom) {
        bust[i] = 1;
        const inOval = Math.pow((x - oval.x) / oval.rx, 2) + Math.pow((y - oval.y) / oval.ry, 2) <= 1;
        if ((inOval || inSkin) && densityMask[i]) skinArea++;
      }
    }
    c.putImageData(imageData, 0, 0);
    const integral = new Float64Array((w + 1) * (h + 1));
    for (let y = 0; y < h; y++) {
      let row = 0;
      for (let x = 0; x < w; x++) {
        row += brightness[y * w + x];
        integral[(y + 1) * (w + 1) + x + 1] = integral[y * (w + 1) + x + 1] + row;
      }
    }
    return {
      w, h, data, subject: subject.mask, foreground: densityMask, bust, skin, brightness, integral,
      face: { x: face.x, y: face.y, width: face.width, height: face.height, oval },
      FACE_L, avgSkin, skinArea, sourceCanvas: small, fallback: subject.fallback, bw: face.bw
    };
  }

  function isInsideFace(a, x, y, extra) {
    const o = a.face.oval;
    return Math.pow((x - o.x) / (o.rx + extra), 2) + Math.pow((y - o.y) / (o.ry + extra), 2) <= 1;
  }

  function patchStats(a, x, y, radius) {
    const x0 = Math.max(0, Math.floor(x - radius)), x1 = Math.min(a.w - 1, Math.ceil(x + radius));
    const y0 = Math.max(0, Math.floor(y - radius)), y1 = Math.min(a.h - 1, Math.ceil(y + radius));
    let n = 0, skinN = 0, darkN = 0, brightN = 0, r = 0, g = 0, b = 0, l = 0;
    const r2 = radius * radius;
    for (let py = y0; py <= y1; py++) for (let px = x0; px <= x1; px++) {
      const dx = px - x, dy = py - y;
      if (dx * dx + dy * dy > r2) continue;
      const i = py * a.w + px;
      if (!a.subject[i]) continue;
      const p = i * 4;
      r += a.data[p]; g += a.data[p + 1]; b += a.data[p + 2]; l += a.brightness[i]; n++;
      if (a.skin[i]) skinN++;
      if (a.brightness[i] < a.FACE_L * 0.38) darkN++;
      if (a.brightness[i] > a.FACE_L * 0.72) brightN++;
    }
    return n ? { n, skinN, darkN, brightN, r: r / n, g: g / n, b: b / n, l: l / n } :
      { n: 0, skinN: 0, darkN: 0, brightN: 0, r: 180, g: 170, b: 165, l: 0 };
  }

  function integralAverage(a, x, y, radius) {
    const x0 = clamp(Math.floor(x - radius), 0, a.w - 1), x1 = clamp(Math.ceil(x + radius), 0, a.w - 1);
    const y0 = clamp(Math.floor(y - radius), 0, a.h - 1), y1 = clamp(Math.ceil(y + radius), 0, a.h - 1);
    const stride = a.w + 1, ii = a.integral;
    const sum = ii[(y1 + 1) * stride + x1 + 1] - ii[y0 * stride + x1 + 1] - ii[(y1 + 1) * stride + x0] + ii[y0 * stride + x0];
    return sum / Math.max(1, (x1 - x0 + 1) * (y1 - y0 + 1));
  }

  function droneColor(r, g, b, L, kind) {
    let cr = r * 1.35 + 30, cg = g * 1.35 + 20, cb = b * 1.35 + 25;
    const mean = (cr + cg + cb) / 3;
    cr = Math.max(0, mean + (cr - mean) * 1.45);
    cg = Math.max(0, mean + (cg - mean) * 1.45);
    cb = Math.max(0, mean + (cb - mean) * 1.45);
    const max = Math.max(1, cr, cg, cb);
    cr = cr * 255 / max; cg = cg * 255 / max; cb = cb * 255 / max;
    if (kind === "line") {
      cr = cr * 0.62 + 255 * 0.3; cg = cg * 0.62 + 255 * 0.3; cb = cb * 0.62 + 255 * 0.3;
    } else {
      const v = Math.min(1, 0.5 + 0.7 * Math.pow(Math.max(0, L), 0.9));
      cr *= v; cg *= v; cb *= v;
    }
    return [Math.round(clamp(cr, 0, 255)), Math.round(clamp(cg, 0, 255)), Math.round(clamp(cb, 0, 255))];
  }

  function photoDroneColor(r, g, b, L) {
    // Keep the source colors and dark details when a drone grid represents a full photo.
    const gain = 0.72 + 0.28 * clamp(L / 0.66, 0, 1);
    return [r, g, b].map(v => Math.round(clamp(v * gain, 0, 255)));
  }

  function referenceDroneColor(r, g, b, L) {
    // Map the photo's light and dark detail into the cool white-lavender lights in the reference.
    const sourceL = (0.299 * r + 0.587 * g + 0.114 * b) / 255;
    const detail = Math.pow(clamp((L * 0.72 + sourceL * 0.28 - 0.025) / 0.92, 0, 1), 0.78);
    const dark = [62, 57, 91];
    const light = [247, 239, 255];
    return dark.map((v, i) => Math.round(lerp(v, light[i], detail)));
  }

  function colorCss(rgb, alpha) {
    return "rgba(" + rgb[0] + "," + rgb[1] + "," + rgb[2] + "," + alpha + ")";
  }

  const glyphs = {
    "A":[[[0,6],[2,0],[4,6]],[[0.7,4],[3.3,4]]],
    "B":[[[0,6],[0,0],[3,0],[4,1],[4,2],[3,3],[0,3]],[[3,3],[4,4],[4,5],[3,6],[0,6]]],
    "C":[[[4,1],[3,0],[1,0],[0,1],[0,5],[1,6],[3,6],[4,5]]],
    "D":[[[0,0],[0,6],[2.5,6],[4,4.5],[4,1.5],[2.5,0],[0,0]]],
    "E":[[[4,0],[0,0],[0,6],[4,6]],[[0,3],[3,3]]],
    "F":[[[4,0],[0,0],[0,6]],[[0,3],[3,3]]],
    "G":[[[4,1],[3,0],[1,0],[0,1],[0,5],[1,6],[3,6],[4,5],[4,3.5],[2.5,3.5]]],
    "H":[[[0,0],[0,6]],[[4,0],[4,6]],[[0,3],[4,3]]],
    "I":[[[1,0],[3,0]],[[2,0],[2,6]],[[1,6],[3,6]]],
    "J":[[[4,0],[4,5],[3,6],[1,6],[0,5]]],
    "K":[[[0,0],[0,6]],[[4,0],[0,3.5]],[[1.3,2.6],[4,6]]],
    "L":[[[0,0],[0,6],[4,6]]],
    "M":[[[0,6],[0,0],[2,3],[4,0],[4,6]]],
    "N":[[[0,6],[0,0],[4,6],[4,0]]],
    "O":[[[1,0],[3,0],[4,1],[4,5],[3,6],[1,6],[0,5],[0,1],[1,0]]],
    "P":[[[0,6],[0,0],[3,0],[4,1],[4,2],[3,3],[0,3]]],
    "Q":[[[1,0],[3,0],[4,1],[4,5],[3,6],[1,6],[0,5],[0,1],[1,0]],[[2.5,4.5],[4,6]]],
    "R":[[[0,6],[0,0],[3,0],[4,1],[4,2],[3,3],[0,3]],[[2,3],[4,6]]],
    "S":[[[4,1],[3,0],[1,0],[0,1],[0,2],[1,3],[3,3],[4,4],[4,5],[3,6],[1,6],[0,5]]],
    "T":[[[0,0],[4,0]],[[2,0],[2,6]]],
    "U":[[[0,0],[0,5],[1,6],[3,6],[4,5],[4,0]]],
    "V":[[[0,0],[2,6],[4,0]]],
    "W":[[[0,0],[1,6],[2,3],[3,6],[4,0]]],
    "X":[[[0,0],[4,6]],[[4,0],[0,6]]],
    "Y":[[[0,0],[2,3],[4,0]],[[2,3],[2,6]]],
    "Z":[[[0,0],[4,0],[0,6],[4,6]]],
    "0":[[[1,0],[3,0],[4,1],[4,5],[3,6],[1,6],[0,5],[0,1],[1,0]]],
    "1":[[[1,1],[2,0],[2,6]],[[1,6],[3,6]]],
    "2":[[[0,1],[1,0],[3,0],[4,1],[4,2],[0,6],[4,6]]],
    "3":[[[0,1],[1,0],[3,0],[4,1],[4,2],[3,3],[1.5,3]],[[3,3],[4,4],[4,5],[3,6],[1,6],[0,5]]],
    "4":[[[3,6],[3,0],[0,4],[4,4]]],
    "5":[[[4,0],[0,0],[0,3],[3,3],[4,4],[4,5],[3,6],[0,6]]],
    "6":[[[4,0.5],[3,0],[1,0],[0,1],[0,5],[1,6],[3,6],[4,5],[4,4],[3,3],[0,3]]],
    "7":[[[0,0],[4,0],[1.5,6]]],
    "8":[[[1,3],[0,2],[0,1],[1,0],[3,0],[4,1],[4,2],[3,3],[1,3],[0,4],[0,5],[1,6],[3,6],[4,5],[4,4],[3,3]]],
    "9":[[[4,3],[1,3],[0,2],[0,1],[1,0],[3,0],[4,1],[4,5],[3,6],[1,6]]],
    "-":[[[1,3],[3,3]]],
    "!":[[[2,0],[2,4.2]],[[2,6],[2,6]]],
    ".":[[[2,6],[2,6]]],
    "♥":[[[2,6],[0,3],[0,1],[1,0],[2,1],[3,0],[4,1],[4,3],[2,6]]]
  };

  function makeNameTargets(text, textH, width) {
    const upper = text.toUpperCase().slice(0, 24);
    if (!upper) return [];
    const baseUnit = textH / 6;
    const natural = upper.length * 4 * baseUnit + Math.max(0, upper.length - 1) * 1.6 * baseUnit;
    const fit = Math.min(1, width * 0.82 / Math.max(1, natural));
    const unit = baseUnit * fit;
    const step = 0.78 * unit;
    const totalW = upper.length * 4 * unit + Math.max(0, upper.length - 1) * 1.6 * unit;
    let xOffset = (width - totalW) * 0.5;
    const points = [];
    for (let ci = 0; ci < upper.length; ci++) {
      const strokes = glyphs[upper[ci]] || [];
      for (const line of strokes) {
        for (let si = 0; si < line.length - 1; si++) {
          const a = line[si], b = line[si + 1];
          const len = Math.hypot(b[0] - a[0], b[1] - a[1]) * unit;
          const count = Math.max(1, Math.floor(len / step));
          for (let k = 0; k <= count; k++) {
            const u = k / count;
            const x = xOffset + (a[0] + (b[0] - a[0]) * u) * unit;
            const y = (a[1] + (b[1] - a[1]) * u) * unit;
            if (points.every(p => Math.hypot(p.x - x, p.y - y) >= 0.7 * step)) points.push({ x, y, step });
          }
        }
      }
      xOffset += (4 + 1.6) * unit;
    }
    return points;
  }

  function addSpatial(hash, point, minDistance) {
    const cell = minDistance;
    const gx = Math.floor(point.x / cell), gy = Math.floor(point.y / cell);
    for (let yy = gy - 1; yy <= gy + 1; yy++) for (let xx = gx - 1; xx <= gx + 1; xx++) {
      const bucket = hash.get(xx + ":" + yy);
      if (bucket) for (const p of bucket) if (Math.hypot(p.x - point.x, p.y - point.y) < minDistance) return false;
    }
    const key = gx + ":" + gy;
    if (!hash.has(key)) hash.set(key, []);
    hash.get(key).push(point);
    return true;
  }

  function buildDrones() {
    if (!analysis || !layout) { drones = []; eyeDots = []; return; }
    const a = analysis, scale = layout.scale;
    const portraitWidth = a.w * scale;
    const factor = clamp(portraitWidth / 900, 0.6, 1);
    const standardSpacing = Math.max(5, Math.sqrt(a.skinArea * scale * scale / (2400 * 0.62 * factor)));
    // Spread a bounded number of dots over the full photo for smoother animation.
    const fullFrameSpacing = Math.sqrt((layout.portraitW * layout.portraitH) / (12000 * 0.866));
    const sp = FULL_PHOTO_MODE
      ? clamp(fullFrameSpacing, 4.4, 6.8)
      : REFERENCE_DRONE_MODE ? clamp(fullFrameSpacing, 4.4, 6.8) : standardSpacing;
    droneRadius = Math.max(1.4, sp * 0.2);
    const spPhoto = sp / scale;
    const rad = Math.max(1, Math.round(spPhoto * 0.4));
    const hash = new Map(), made = [];
    const add = (x, y, rgb, L, kind, extras) => {
      const point = { x, y };
      if (!addSpatial(hash, point, kind === "edge" ? spPhoto * 0.92 : kind === "line" ? spPhoto * 0.98 : spPhoto * 0.62)) return null;
      const face = isInsideFace(a, x, y, 0);
      const tint = kind === "name" ? [255, 196, 140] :
        (REFERENCE_DRONE_MODE ? referenceDroneColor(rgb[0], rgb[1], rgb[2], L) :
          FULL_PHOTO_MODE ? photoDroneColor(rgb[0], rgb[1], rgb[2], L) :
          droneColor(rgb[0], rgb[1], rgb[2], L, kind === "line" ? "line" : "skin"));
      const d = Object.assign({
        x, y, rgb: tint, L, kind, face, skin: !!(a.skin[Math.round(y) * a.w + Math.round(x)]),
        hair: !FULL_PHOTO_MODE && !face && L < 0.42 &&
          (!REFERENCE_DRONE_MODE || y < a.face.y + a.face.height * 0.4),
        delay: Math.random() * 0.22, eye: false
      }, extras || {});
      made.push(d);
      return d;
    };

    if (REFERENCE_DRONE_MODE) {
      // A tight, jittered hex field makes the whole person read like a physical drone portrait.
      const foreground = a.foreground || a.subject;
      const rowStep = spPhoto * 0.866;
      for (let row = 0, y = spPhoto * 0.5; y < a.h; row++, y += rowStep) {
        const offset = row % 2 ? spPhoto * 0.5 : 0;
        let col = 0;
        for (let x = spPhoto * 0.5 + offset; x < a.w; x += spPhoto, col++) {
          // Small repeatable offsets keep the points from looking like a rigid LED sign.
          let seed = ((row + 1) * 73856093 ^ (col + 1) * 19349663) >>> 0;
          seed = (seed ^ (seed >>> 13)) * 1274126177 >>> 0;
          const jx = ((seed / 4294967296) - 0.5) * spPhoto * 0.16;
          seed = (seed ^ (seed >>> 16)) * 2246822519 >>> 0;
          const jy = ((seed / 4294967296) - 0.5) * spPhoto * 0.16;
          const px = x + jx, py = y + jy;
          const ix = Math.round(px), iy = Math.round(py), i = iy * a.w + ix;
          if (ix < 0 || iy < 0 || ix >= a.w || iy >= a.h || !a.bust[i] || !foreground[i]) continue;
          const patch = patchStats(a, px, py, rad);
          add(px, py, [patch.r, patch.g, patch.b], a.brightness[i], "reference");
        }
      }
      const namePoints = makeNameTargets(name, layout.textH, W);
      for (const p of namePoints) {
        made.push({
          x: p.x, y: a.h + 1, rgb: [255, 196, 140], L: 1, kind: "name", face: false, skin: false,
          hair: false, delay: Math.random() * 0.22, nameX: p.x, nameY: p.y
        });
      }
      assignGlobePoints(made);
      assignLaunchSpots(made);
      drones = made;
      return;
    }

    if (FULL_PHOTO_MODE) {
      // Every part of the original photo becomes separate lights; no photo image is drawn on the canvas.
      const rowStep = spPhoto * 0.866;
      for (let row = 0, y = spPhoto * 0.5; y < a.h; row++, y += rowStep) {
        const offset = row % 2 ? spPhoto * 0.5 : 0;
        let col = 0;
        for (let x = spPhoto * 0.5 + offset; x < a.w; x += spPhoto, col++) {
          // Tiny fixed offsets keep the full-frame lights from reading like a rigid screen grid.
          let seed = ((row + 1) * 73856093 ^ (col + 1) * 19349663) >>> 0;
          seed = (seed ^ (seed >>> 13)) * 1274126177 >>> 0;
          const jx = ((seed / 4294967296) - 0.5) * spPhoto * 0.16;
          seed = (seed ^ (seed >>> 16)) * 2246822519 >>> 0;
          const jy = ((seed / 4294967296) - 0.5) * spPhoto * 0.16;
          const px = x + jx, py = y + jy;
          const ix = Math.round(px), iy = Math.round(py), i = iy * a.w + ix;
          if (ix < 0 || iy < 0 || ix >= a.w || iy >= a.h || !a.bust[i]) continue;
          const patch = patchStats(a, px, py, rad);
          add(px, py, [patch.r, patch.g, patch.b], a.brightness[i], "photo");
        }
      }
      const namePoints = makeNameTargets(name, layout.textH, W);
      for (const p of namePoints) {
        made.push({
          x: p.x, y: a.h + 1, rgb: [255, 196, 140], L: 1, kind: "name", face: false, skin: false,
          hair: false, delay: Math.random() * 0.22, nameX: p.x, nameY: p.y
        });
      }
      assignGlobePoints(made);
      assignLaunchSpots(made);
      drones = made;
      return;
    }

    // Silhouette points follow the segmented subject edge and skip its straight photo bottom.
    const edgeCandidates = [];
    for (let y = 1; y < a.h - 1; y++) {
      if (y > a.h * 0.91) continue;
      for (let x = 1; x < a.w - 1; x++) {
        const i = y * a.w + x;
        if (!a.subject[i]) continue;
        if (!a.subject[i - 1] || !a.subject[i + 1] || !a.subject[i - a.w] || !a.subject[i + a.w]) {
          const dx = a.face.x - x, dy = a.face.y - y, len = Math.max(1, Math.hypot(dx, dy));
          const ix = clamp(Math.round(x + dx / len * rad * 2.2), 0, a.w - 1);
          const iy = clamp(Math.round(y + dy / len * rad * 2.2), 0, a.h - 1);
          const p = (iy * a.w + ix) * 4;
          edgeCandidates.push({ x, y, color: [a.data[p], a.data[p + 1], a.data[p + 2]], L: a.brightness[i] });
        }
      }
    }
    const edgeStep = Math.max(1, spPhoto * 0.92);
    let lastEdge = null;
    for (const e of edgeCandidates) {
      if (!lastEdge || Math.hypot(e.x - lastEdge.x, e.y - lastEdge.y) >= edgeStep) {
        const dot = add(e.x, e.y, e.color, e.L, "edge");
        if (dot) lastEdge = e;
      }
    }

    // The face and skin use a clean staggered hex grid of sharp light dots.
    const rowStep = spPhoto * 0.866;
    for (let row = 0, y = spPhoto * 0.5; y < a.h; row++, y += rowStep) {
      const offset = row % 2 ? spPhoto * 0.5 : 0;
      for (let x = spPhoto * 0.5 + offset; x < a.w; x += spPhoto) {
        const ix = Math.round(x), iy = Math.round(y), i = iy * a.w + ix;
        if (ix >= a.w || iy >= a.h || !a.bust[i]) continue;
        const inFace = isInsideFace(a, x, y, 0);
        const patch = patchStats(a, x, y, rad);
        if (!inFace && patch.skinN <= patch.n * 0.5) continue;
        const L = a.brightness[i];
        let eye = false;
        if (inFace) {
          const local = integralAverage(a, x, y, 8);
          const darker = patch.n && patch.darkN / patch.n > 0.3;
          const tooDim = L < local * 0.8;
          const r = patch.r / 255, g = patch.g / 255, b = patch.b / 255;
          const max = Math.max(r, g, b), min = Math.min(r, g, b), delta = max - min;
          let hue = 0;
          if (delta) {
            if (max === r) hue = 60 * (((g - b) / delta) % 6);
            else if (max === g) hue = 60 * ((b - r) / delta + 2);
            else hue = 60 * ((r - g) / delta + 4);
            if (hue < 0) hue += 360;
          }
          const sat = max ? delta / max : 0;
          const lips = (hue < 15 || hue > 335) && sat > 0.3;
          const darkFace = patch.n && (darker || (tooDim && !lips));
          const inEyeBand = (y - (a.face.y - a.face.height * 0.5)) / a.face.height > 0.12 &&
            (y - (a.face.y - a.face.height * 0.5)) / a.face.height < 0.50;
          eye = inEyeBand && patch.darkN > patch.n * 0.12 && patch.brightN > patch.n * 0.16;
          if (L < a.FACE_L * 0.6 || darkFace) {
            if (eye) eyeDots.push({ x, y, rgb: a.avgSkin.slice(), delay: Math.random() * 0.22, kind: "eyelid" });
            continue;
          }
        }
        const dot = add(x, y, [patch.r, patch.g, patch.b], L, "fill", { eye });
        if (dot && eye) eyeDots.push({ x, y, rgb: a.avgSkin.slice(), delay: dot.delay, kind: "eyelid" });
      }
    }

    // Hair and clothing are edge-like line art, selected strongest first from a blurred gradient.
    const grad = [];
    const gray = new Float32Array(a.w * a.h);
    for (let i = 0; i < gray.length; i++) {
      const p = i * 4;
      gray[i] = 0.299 * a.data[p] + 0.587 * a.data[p + 1] + 0.114 * a.data[p + 2];
    }
    const blurred = new Float32Array(gray.length);
    for (let y = 1; y < a.h - 1; y++) for (let x = 1; x < a.w - 1; x++) {
      let sum = 0;
      for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) sum += gray[(y + dy) * a.w + x + dx];
      blurred[y * a.w + x] = sum / 9;
    }
    for (let y = 1; y < a.h - 1; y++) for (let x = 1; x < a.w - 1; x++) {
      const i = y * a.w + x;
      if (!a.bust[i] || a.skin[i] || isInsideFace(a, x, y, 0)) continue;
      const gx = -blurred[i - a.w - 1] + blurred[i - a.w + 1] - 2 * blurred[i - 1] + 2 * blurred[i + 1] - blurred[i + a.w - 1] + blurred[i + a.w + 1];
      const gy = -blurred[i - a.w - 1] - 2 * blurred[i - a.w] - blurred[i - a.w + 1] + blurred[i + a.w - 1] + 2 * blurred[i + a.w] + blurred[i + a.w + 1];
      grad.push({ i, x, y, strength: Math.hypot(gx, gy) });
    }
    const threshold = percentile(grad.map(g => g.strength), 0.62);
    grad.sort((a, b) => b.strength - a.strength);
    for (const g of grad) {
      if (g.strength < threshold) break;
      const p = g.i * 4;
      add(g.x, g.y, [a.data[p], a.data[p + 1], a.data[p + 2]], a.brightness[g.i], "line");
    }

    const namePoints = makeNameTargets(name, layout.textH, W);
    for (const p of namePoints) {
      made.push({
        x: p.x, y: a.h + 1, rgb: [255, 196, 140], L: 1, kind: "name", face: false, skin: false,
        hair: false, delay: Math.random() * 0.22, nameX: p.x, nameY: p.y
      });
    }
    assignGlobePoints(made);
    assignLaunchSpots(made);
    drones = made;
  }

  function assignGlobePoints(list) {
    const n = list.length;
    if (!n) return;
    const points = [];
    const golden = Math.PI * (3 - Math.sqrt(5));
    for (let i = 0; i < n; i++) {
      const y = 1 - (i + 0.5) * 2 / n;
      const radius = Math.sqrt(Math.max(0, 1 - y * y));
      const theta = golden * i;
      points.push({ x: Math.cos(theta) * radius, y, z: Math.sin(theta) * radius });
    }
    const bands = Math.max(1, Math.round(Math.sqrt(n) / 1.4));
    const sortedTargets = list.map((d, i) => ({ i, y: d.kind === "name" ? d.nameY + analysis.h + 1 : d.y, x: d.kind === "name" ? d.nameX : d.x }))
      .sort((a, b) => a.y - b.y);
    const sortedSphere = points.map((p, i) => ({ i, y: p.y, x: p.x })).sort((a, b) => a.y - b.y);
    const bandSize = Math.ceil(n / bands);
    for (let b = 0; b < bands; b++) {
      const tBand = sortedTargets.slice(b * bandSize, Math.min(n, (b + 1) * bandSize)).sort((a, b) => a.x - b.x);
      const sBand = sortedSphere.slice(b * bandSize, Math.min(n, (b + 1) * bandSize)).sort((a, b) => a.x - b.x);
      const count = Math.min(tBand.length, sBand.length);
      for (let j = 0; j < count; j++) list[tBand[j].i].sphere = points[sBand[j].i];
    }
    for (const d of list) if (!d.sphere) d.sphere = points[Math.floor(Math.random() * n)];
  }

  function targetX(d) {
    return d.kind === "name" ? d.nameX : layout.left + d.x * layout.scale;
  }

  function assignLaunchSpots(list) {
    const ordered = list.slice().sort((a, b) => targetX(a) - targetX(b));
    const cols = Math.max(1, Math.ceil(ordered.length / 10));
    for (let i = 0; i < ordered.length; i++) {
      const row = Math.floor(i / cols), col = i % cols;
      ordered[i].launchX = W * 0.06 + col / cols * W * 0.88;
      ordered[i].launchY = H * 0.975 + row * H * 0.0016;
    }
  }

  function makeLayout() {
    if (!analysis) { layout = null; return; }
    horizon = H * 0.965;
    const textH = name ? Math.min(H * 0.06, W * 0.1) : 0;
    const gap = name ? H * 0.02 : 0;
    const room = horizon - H * (W > H ? 0.14 : 0.11);
    // Leave a little more night sky around the drone portrait.
    const scale = 0.87 * Math.min(W * 0.9 / analysis.w, Math.max(1, (room - textH - gap) / analysis.h));
    const portraitW = analysis.w * scale, portraitH = analysis.h * scale;
    const spare = room - portraitH - gap - textH;
    let top = W > H ? spare - H * 0.04 : spare * 0.45;
    top = Math.max(H * 0.025, top);
    layout = {
      scale, portraitW, portraitH, left: (W - portraitW) * 0.5, top, textH, gap,
      nameTop: top + portraitH + gap, blockH: portraitH + gap + textH,
      globeX: W * 0.5, globeY: top + (portraitH + gap + textH) * 0.47,
      globeR: 0.4 * Math.min(portraitW, portraitH + gap + textH)
    };
  }

  function renderSkyline() {
    skyline.width = Math.max(1, Math.round(W * DPR));
    skyline.height = Math.max(1, Math.round(H * DPR));
    const c = skyline.getContext("2d");
    c.setTransform(DPR, 0, 0, DPR, 0, 0);
    c.clearRect(0, 0, W, H);
    const glow = c.createLinearGradient(0, H * 0.8, 0, horizon);
    glow.addColorStop(0, "rgba(70,35,90,0)");
    glow.addColorStop(1, "rgba(90,45,80,0.45)");
    c.fillStyle = glow;
    c.fillRect(0, H * 0.8, W, horizon - H * 0.8);
    const scale = clamp(W / 1100, 0.45, 1);
    let x = 0;
    while (x < W) {
      const rand = Math.random();
      const bw = (18 + Math.random() * 55) * scale;
      const bh = H * (0.03 + Math.random() * Math.random() * (W > H ? 0.10 : 0.07));
      c.fillStyle = "#030306";
      c.fillRect(x, horizon - bh, bw, bh);
      if (Math.random() < 0.12) {
        c.fillRect(x + bw * 0.5 - 1, horizon - bh - H * 0.025, 2, H * 0.025);
      }
      for (let wy = horizon - bh + 6; wy < horizon - 4; wy += 7) {
        for (let wx = x + 4; wx < x + bw - 2; wx += 6) {
          if (Math.random() < 0.06) {
            c.fillStyle = "rgba(255," + Math.round(random(190, 240)) + ",120," + random(0.25, 0.6).toFixed(2) + ")";
            c.fillRect(wx, wy, 2, 2);
          }
        }
      }
      x += bw;
    }
    c.fillStyle = "#000";
    c.fillRect(0, horizon, W, H - horizon);
  }

  function resize() {
    W = Math.max(1, window.innerWidth);
    H = Math.max(1, window.innerHeight);
    DPR = Math.min(2, window.devicePixelRatio || 1);
    canvas.width = Math.round(W * DPR);
    canvas.height = Math.round(H * DPR);
    canvas.style.width = W + "px";
    canvas.style.height = H + "px";
    ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
    horizon = H * 0.965;
    makeLayout();
    renderSkyline();
    if (analysis) buildDrones();
  }

  async function loadPhoto(src) {
    if (!src) {
      sourceImage = null; analysis = null; drones = []; eyeDots = [];
      makeLayout();
      return;
    }
    const img = new Image();
    if (!src.startsWith("data:") && !src.startsWith("blob:")) img.crossOrigin = "anonymous";
    img.onload = () => {
      try {
        sourceImage = img;
        analysis = processImage(img, null, true);
        makeLayout();
        buildDrones();
      } catch (err) {
        console.error("Could not read this photo locally:", err);
        sourceImage = null; analysis = null; drones = []; eyeDots = [];
      }
    };
    img.onerror = () => {
      console.error("Could not load the selected photo.");
      sourceImage = null; analysis = null; drones = []; eyeDots = [];
    };
    img.src = src;
  }

  window.addEventListener("resize", () => requestAnimationFrame(resize), { passive: true });

  function phaseEase(t, start, end, delay) {
    const p = (t - start) / (end - start);
    return smoothstep((p - delay) / Math.max(0.0001, 1 - delay));
  }

  function getTarget(d) {
    if (d.kind === "name") return { x: d.nameX, y: layout.nameTop + d.nameY };
    return { x: layout.left + d.x * layout.scale, y: layout.top + d.y * layout.scale };
  }

  function getGlobe(d, t) {
    const angle = TAU * (smoothstep((t - 1.5) / 6.5) + smoothstep((t - 19.6) / 6.5));
    const p = d.sphere;
    const c = Math.cos(angle), s = Math.sin(angle);
    const x = p.x * c + p.z * s;
    const z = -p.x * s + p.z * c;
    const perspective = 1 / (1.6 - z * 0.5);
    return {
      x: layout.globeX + x * layout.globeR * 1.25 * perspective,
      y: layout.globeY + p.y * layout.globeR * 1.25 * perspective,
      light: 0.35 + 0.65 * (z + 1) * 0.5
    };
  }

  function portraitFade(d) {
    if (d.kind === "name") return 1;
    return 0.12 + 0.88 * smoothstep((analysis.h * 0.985 - d.y) / (analysis.h * 0.2));
  }

  function holdWeight(t) {
    return smoothstep((t - 8.3) / 0.36) * (1 - smoothstep((t - 19.0) / 0.3));
  }

  function getPortraitPoint(d, t) {
    const p = getTarget(d);
    if (d.kind === "name" || !analysis) return p;
    const hold = holdWeight(t);
    if (hold <= 0) return p;
    const faceCX = layout.left + analysis.face.x * layout.scale;
    const faceBottom = layout.top + (analysis.face.y + analysis.face.height * 0.5) * layout.scale;
    const breath = 1 + 0.007 * Math.sin(TAU * t / 4.8) * hold;
    let x = faceCX + (p.x - faceCX) * breath;
    let y = faceBottom + (p.y - faceBottom) * breath - 0.003 * layout.portraitH * hold;
    if (d.hair) {
      const faceTop = analysis.face.y - analysis.face.height * 0.5;
      const down = clamp((d.y - faceTop) / Math.max(1, analysis.h * 0.65), 0, 1);
      const ox = (d.x - analysis.face.x) / Math.max(1, analysis.face.width * 0.5);
      const outside = Math.max(0, Math.hypot(ox, (d.y - analysis.face.y) / Math.max(1, analysis.face.height * 0.5)) - 1);
      const weight = down * smoothstep(outside / 1.4) * hold;
      const side = d.x < analysis.face.x ? -1 : 1;
      const dx = weight * (3.4 * Math.sin(1.1 * t - d.y * 0.011) + Math.sin(2.3 * t + d.y * 0.03)) +
        weight * side * 1.1 * Math.sin(0.55 * t - d.y * 0.0055);
      const dy = weight * 0.6 * Math.sin(1.1 * t - d.y * 0.011 + 1.3);
      x += dx * layout.scale;
      y += dy * layout.scale;
    }
    return { x, y };
  }

  function droneState(d, t) {
    const launch = { x: d.launchX || 0, y: d.launchY || horizon + 2 };
    const globe = getGlobe(d, t);
    const target = getPortraitPoint(d, t);
    let x = launch.x, y = launch.y, alpha = 0, light = 1;
    if (t < 1.2) {
      alpha = 0.5 * smoothstep((t - d.delay * 2.5) / 0.5);
    } else if (t < 4) {
      const q = phaseEase(t, 1.2, 4, d.delay);
      x = lerp(launch.x, globe.x, q); y = lerp(launch.y, globe.y, q);
      alpha = lerp(0.5, globe.light, q); light = globe.light;
    } else if (t < 4.8) {
      x = globe.x; y = globe.y; alpha = globe.light; light = globe.light;
    } else if (t < 8.3) {
      const q = phaseEase(t, 4.8, 8.3, d.delay);
      x = lerp(globe.x, target.x, q); y = lerp(globe.y, target.y, q);
      alpha = lerp(globe.light, portraitFade(d), q); light = alpha;
    } else if (t < 19.3) {
      x = target.x; y = target.y; alpha = portraitFade(d);
    } else if (t < 22.8) {
      const q = phaseEase(t, 19.3, 22.8, d.delay);
      x = lerp(target.x, globe.x, q); y = lerp(target.y, globe.y, q);
      alpha = lerp(portraitFade(d), globe.light, q); light = globe.light;
    } else {
      const q = phaseEase(t, 22.8, 26.2, d.delay);
      x = lerp(globe.x, launch.x, q); y = lerp(globe.y, launch.y, q);
      alpha = lerp(globe.light, 1, q);
      if (t >= 26) alpha *= 1 - smoothstep((t - 26) / 1);
    }
    return { x, y, alpha: clamp(alpha, 0, 1), light };
  }

  function drawDot(target, x, y, rgb, alpha, radius) {
    if (alpha <= 0.005) return;
    const r = radius || droneRadius;
    target.globalAlpha = alpha;
    target.fillStyle = colorCss(rgb, 1);
    target.beginPath();
    target.arc(x, y, r, 0, TAU);
    target.fill();
    const whiteMix = REFERENCE_DRONE_MODE ? 0.46 : FULL_PHOTO_MODE ? 0.25 : 0.7;
    const white = [Math.round(rgb[0] * (1 - whiteMix) + 255 * whiteMix), Math.round(rgb[1] * (1 - whiteMix) + 255 * whiteMix), Math.round(rgb[2] * (1 - whiteMix) + 255 * whiteMix)];
    target.fillStyle = colorCss(white, 1);
    target.beginPath();
    target.arc(x, y, r * 0.58, 0, TAU);
    target.fill();
    target.globalAlpha = 1;
  }

  function blinkAmount(t) {
    const starts = [1.2, 5.1, 5.45, 9.6, 13.4];
    const cycle = 15.5;
    const local = ((t % cycle) + cycle) % cycle;
    let amount = 0;
    for (const start of starts) {
      let delta = local - start;
      if (delta < 0) delta += cycle;
      if (delta >= 0 && delta <= 0.26) {
        const u = delta / 0.26;
        amount = Math.max(amount, Math.pow(Math.max(0, Math.sin(Math.PI * u)), 0.7));
      }
    }
    return amount * holdWeight(t);
  }

  function drawDrones(target, t) {
    if (!analysis || !layout) return;
    for (const d of drones) {
      const state = droneState(d, t);
      const radius = d.kind === "name" ? Math.max(1.4, droneRadius * 0.85) : droneRadius;
      drawDot(target, state.x, state.y, d.rgb, state.alpha * (d.background ? 0.34 : 1), radius);
    }
    const blink = blinkAmount(t);
    if (blink > 0.01) {
      const faceCenter = getTarget({ kind: "portrait", x: analysis.face.x, y: analysis.face.y });
      for (const eye of eyeDots) {
        const fake = { kind: "portrait", x: eye.x, y: eye.y, hair: false };
        const point = getPortraitPoint(fake, t);
        drawDot(target, point.x, point.y, eye.rgb, blink * 0.88, droneRadius * 0.9);
      }
    }
  }

  function portraitExclusion() {
    if (!analysis || !layout) return null;
    const f = analysis.face;
    const pad = Math.max(5, Math.min(W, H) * 0.025);
    const x = layout.left + (f.x - f.width * 0.62) * layout.scale - pad;
    const y = layout.top + (f.y - f.height * 0.62) * layout.scale - pad;
    const w = f.width * 1.24 * layout.scale + pad * 2;
    const h = f.height * 1.24 * layout.scale + pad * 2;
    return { x, y, w, h };
  }

  function insidePortraitBox(x, y, pad) {
    if (!layout || !analysis) return false;
    const f = analysis.face;
    const extra = pad || 0;
    const cx = layout.left + f.x * layout.scale;
    const cy = layout.top + f.y * layout.scale;
    const rx = f.width * 0.62 * layout.scale + extra;
    const ry = f.height * 0.62 * layout.scale + extra;
    return Math.pow((x - cx) / rx, 2) + Math.pow((y - cy) / ry, 2) <= 1;
  }

  function chooseFireworkTarget() {
    for (let tries = 0; tries < 30; tries++) {
      const x = random(W * 0.04, W * 0.96);
      const y = random(H * 0.08, horizon * 0.8);
      if (!insidePortraitBox(x, y, Math.min(W, H) * 0.1)) return { x, y };
    }
    return null;
  }

  function spawnRocket() {
    const target = chooseFireworkTarget();
    if (!target) return;
    const flight = random(0.9, 1.5);
    const rocket = {
      x: random(W * 0.04, W * 0.96), y: horizon + 4,
      sx: 0, sy: horizon + 4, tx: target.x, ty: target.y,
      age: 0, flight, hue: random(0, 360)
    };
    rocket.sx = rocket.x;
    rockets.push(rocket);
  }

  function randomPaletteHue() {
    const palette = [[0, 30], [45, 55], [120, 160], [190, 210], [280, 320], [330, 350]];
    const range = palette[Math.floor(Math.random() * palette.length)];
    return random(range[0], range[1]);
  }

  function burstAt(x, y) {
    const count = Math.floor(random(110, 191));
    const minDim = Math.min(W, H);
    const willow = Math.random() < 0.18;
    const hue = randomPaletteHue();
    for (let i = 0; i < count; i++) {
      const ring = Math.random() < 0.30;
      const theta = Math.random() * TAU;
      const speed = ring ? minDim * random(0.2, 0.32) : minDim * random(0.2, 0.32);
      const life = willow ? random(2.6, 3.6) : random(1.3, 2.2);
      const sparkHue = willow ? 40 : (hue + random(-10, 10) + 360) % 360;
      sparks.push({
        x, y, vx: Math.cos(theta) * speed, vy: Math.sin(theta) * speed,
        age: 0, life, drag: willow ? 1.6 : 1.1,
        color: willow ? "rgb(255,200,120)" : "hsl(" + sparkHue + ",100%,64%)",
        ring, willow
      });
    }
    flashes.push({ x, y, age: 0 });
  }

  function advanceFireworks(dt) {
    fireworkTime += dt;
    if (fireworkTime >= nextFireworkAt) {
      spawnRocket();
      const activeShow = showTime >= 6 && showTime <= 20;
      nextFireworkAt = fireworkTime + (activeShow ? random(0.3, 0.8) : random(0.9, 2.2));
      if (activeShow && Math.random() < 0.16) {
        const second = chooseFireworkTarget();
        if (second) {
          const flight = random(0.9, 1.5);
          const x = random(W * 0.04, W * 0.96);
          const rocket = { x, y: horizon + 4, sx: x, sy: horizon + 4, tx: second.x, ty: second.y, age: 0, flight, hue: random(0, 360) };
          rockets.push(rocket);
        }
      }
    }
    for (let i = rockets.length - 1; i >= 0; i--) {
      const r = rockets[i];
      r.age += dt;
      const u = clamp(r.age / r.flight, 0, 1);
      const e = 1 - Math.pow(1 - u, 2.4);
      r.x = lerp(r.sx, r.tx, e);
      r.y = lerp(r.sy, r.ty, e);
      if (r.age >= r.flight) {
        burstAt(r.tx, r.ty);
        rockets.splice(i, 1);
      }
    }
    for (let i = sparks.length - 1; i >= 0; i--) {
      const p = sparks[i];
      p.age += dt;
      p.vx *= Math.exp(-p.drag * dt);
      p.vy *= Math.exp(-p.drag * dt);
      p.vy += H * 0.09 * dt;
      p.x += p.vx * dt;
      p.y += p.vy * dt;
      if (p.age >= p.life) sparks.splice(i, 1);
    }
    for (let i = flashes.length - 1; i >= 0; i--) {
      flashes[i].age += dt;
      if (flashes[i].age >= 0.6) flashes.splice(i, 1);
    }
  }

  function beginFireworkClip(target) {
    target.save();
    const box = portraitExclusion();
    if (box) {
      target.beginPath();
      target.rect(0, 0, W, H);
      target.rect(box.x, box.y, box.w, box.h);
      try { target.clip("evenodd"); } catch (_) { target.clip(); }
    }
    target.globalCompositeOperation = "lighter";
  }

  function drawFireworks(target) {
    if (!rockets.length && !sparks.length && !flashes.length) return;
    beginFireworkClip(target);
    for (const f of flashes) {
      const fade = 1 - f.age / 0.6;
      const radius = Math.min(W, H) * 0.32;
      const g = target.createRadialGradient(f.x, f.y, 0, f.x, f.y, radius);
      g.addColorStop(0, "rgba(255,225,185," + (0.22 * fade).toFixed(3) + ")");
      g.addColorStop(1, "rgba(255,225,185,0)");
      target.fillStyle = g;
      target.fillRect(f.x - radius, f.y - radius, radius * 2, radius * 2);
    }
    for (const r of rockets) {
      const u = clamp(r.age / r.flight, 0, 1);
      const vx = (r.tx - r.sx) / r.flight;
      const vy = (r.ty - r.sy) / r.flight;
      target.strokeStyle = "rgba(255,220,180,0.8)";
      target.lineWidth = 2;
      target.lineCap = "round";
      target.beginPath();
      target.moveTo(r.x - vx * 0.07, r.y - vy * 0.07);
      target.lineTo(r.x, r.y);
      target.stroke();
    }
    for (const p of sparks) {
      const left = 1 - p.age / p.life;
      let alpha = Math.pow(Math.max(0, left), 1.5);
      if (p.age > p.life * 0.6) alpha *= 0.6 + 0.4 * Math.sin(40 * p.age);
      if (alpha <= 0.01) continue;
      const backX = p.x - p.vx * 0.07, backY = p.y - p.vy * 0.07;
      target.strokeStyle = p.color;
      target.globalAlpha = alpha;
      target.lineWidth = 1.8;
      target.lineCap = "round";
      target.beginPath();
      target.moveTo(backX, backY);
      target.lineTo(p.x, p.y);
      target.stroke();
    }
    target.restore();
  }

  function drawSky(target) {
    const gradient = target.createLinearGradient(0, 0, 0, horizon);
    gradient.addColorStop(0, "#010207");
    gradient.addColorStop(1, "#0a0b1a");
    target.fillStyle = gradient;
    target.fillRect(0, 0, W, H);
  }

  function drawScene(target, t, withLiveFireworks) {
    target.setTransform(DPR, 0, 0, DPR, 0, 0);
    drawSky(target);
    if (withLiveFireworks) drawFireworks(target);
    drawDrones(target, t);
    target.globalAlpha = 1;
    target.globalCompositeOperation = "source-over";
    target.drawImage(skyline, 0, 0, W, H);
  }

  function startSoundtrack() {
    if (!soundEnabled || !soundtrack) return;
    soundtrack.volume = 0.92;
    soundtrack.muted = false;
    try {
      const request = soundtrack.play();
      if (request && typeof request.catch === "function") {
        request.catch(error => console.warn("The browser will start the song after a page click.", error));
      }
    } catch (error) {
      console.warn("Could not start the local song.", error);
    }
  }

  function stopSoundtrack() {
    if (soundtrack) soundtrack.pause();
  }

  function updateSoundButton() {
    const button = controls.querySelector('[data-action="sound"]');
    if (!button) return;
    const songIsPlaying = soundEnabled && soundtrack && !soundtrack.paused && !soundtrack.muted;
    if (songIsPlaying) {
      button.title = "Mute song (M)";
      button.setAttribute("aria-label", "Mute song");
      button.innerHTML = '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M3 9v6h4l5 5V4L7 9H3zm13.5 3c0-1.77-1.02-3.29-2.5-4.03v8.05c1.48-.73 2.5-2.25 2.5-4.02zM14 3.23v2.06c2.89.86 5 3.54 5 6.71s-2.11 5.85-5 6.71v2.06c4.01-.91 7-4.49 7-8.77s-2.99-7.86-7-8.77z"/></svg>';
    } else {
      button.title = soundEnabled ? "Click to enable song (M)" : "Unmute song (M)";
      button.setAttribute("aria-label", soundEnabled ? "Click to enable song" : "Unmute song");
      button.innerHTML = '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M16.5 12c0-1.77-1.02-3.29-2.5-4.03v2.21l2.45 2.45c.03-.2.05-.41.05-.63zm2.5 0c0 .94-.2 1.82-.54 2.64l1.51 1.51C20.63 14.91 21 13.5 21 12c0-4.28-2.99-7.86-7-8.77v2.06c2.89.86 5 3.54 5 6.71zM4.27 3L3 4.27 7.73 9H3v6h4l5 5v-6.73l4.25 4.25c-.67.52-1.42.93-2.25 1.18v2.06c1.38-.31 2.63-.95 3.69-1.81L19.73 21 21 19.73l-9-9L4.27 3zM12 4L9.91 6.09 12 8.18V4z"/></svg>';
    }
  }

  if (soundtrack) {
    soundtrack.addEventListener("playing", updateSoundButton);
    soundtrack.addEventListener("pause", updateSoundButton);
    soundtrack.addEventListener("volumechange", updateSoundButton);
  }

  function makeSaveBurst(target, cx, cy, angle, age) {
    const count = 160;
    const minDim = Math.min(W, H);
    const hue = randomPaletteHue();
    const g = H * 0.09;
    for (let i = 0; i < count; i++) {
      const theta = angle + TAU * i / count;
      const speed = minDim * random(0.2, 0.32);
      const vx = Math.cos(theta) * speed, vy = Math.sin(theta) * speed;
      const drag = Math.random() < 0.18 ? 1.6 : 1.1;
      const life = drag === 1.6 ? random(2.6, 3.6) : random(1.3, 2.2);
      const decay = Math.exp(-drag * age);
      const travel = (1 - decay) / drag;
      const x = cx + vx * travel;
      const y = cy + vy * travel + g * (age / drag - (1 - decay) / (drag * drag));
      const endVx = vx * decay, endVy = vy * decay + g * (1 - decay) / drag;
      const left = 1 - age / life;
      if (left <= 0 || insidePortraitBox(x, y, 0)) continue;
      const alpha = Math.pow(left, 1.5) * (age > life * 0.6 ? 0.6 + 0.4 * Math.sin(40 * age) : 1);
      const color = drag === 1.6 ? "rgb(255,200,120)" : "hsl(" + ((hue + random(-10, 10) + 360) % 360) + ",100%,64%)";
      target.globalAlpha = alpha;
      target.strokeStyle = color;
      target.lineWidth = 1.8;
      target.lineCap = "round";
      target.beginPath();
      target.moveTo(x - endVx * 0.07, y - endVy * 0.07);
      target.lineTo(x, y);
      target.stroke();
    }
  }

  function savePortrait() {
    if (!analysis || !layout) return;
    const out = document.createElement("canvas");
    out.width = Math.round(W * DPR);
    out.height = Math.round(H * DPR);
    const saveCtx = out.getContext("2d");
    saveCtx.setTransform(DPR, 0, 0, DPR, 0, 0);
    drawSky(saveCtx);
    beginFireworkClip(saveCtx);
    const box = layout;
    const cx = box.left + box.portraitW * 0.5;
    const cy = box.top + box.portraitH * 0.46;
    const rx = box.portraitW * 0.58, ry = Math.max(box.portraitH * 0.31, 40);
    for (let i = 0; i < 6; i++) {
      const angle = -Math.PI * 0.5 + TAU * i / 6;
      const x = clamp(cx + Math.cos(angle) * rx, W * 0.04, W * 0.96);
      const y = clamp(cy + Math.sin(angle) * ry, H * 0.08, horizon * 0.82);
      makeSaveBurst(saveCtx, x, y, angle, 0.55);
      const radius = Math.min(W, H) * 0.32;
      const g = saveCtx.createRadialGradient(x, y, 0, x, y, radius);
      g.addColorStop(0, "rgba(255,225,185,0.018)");
      g.addColorStop(1, "rgba(255,225,185,0)");
      saveCtx.fillStyle = g;
      saveCtx.fillRect(x - radius, y - radius, radius * 2, radius * 2);
    }
    saveCtx.restore();
    drawDrones(saveCtx, 14);
    saveCtx.globalAlpha = 1;
    saveCtx.globalCompositeOperation = "source-over";
    saveCtx.drawImage(skyline, 0, 0, W, H);
    out.toBlob(blob => {
      if (!blob) return;
      const url = URL.createObjectURL(blob);
      const link = document.createElement("a");
      const safeName = (name || "portrait").toLowerCase().replace(/[^a-z0-9-]+/g, "-").replace(/^-+|-+$/g, "") || "portrait";
      link.href = url;
      link.download = safeName + "-drone-show.png";
      link.click();
      setTimeout(() => URL.revokeObjectURL(url), 1500);
    }, "image/png");
  }

  function setName(value) {
    name = String(value || "").trim().slice(0, 24);
    storage.set("drone-show-name", name);
    makeLayout();
    if (analysis) buildDrones();
  }

  function choosePhoto() { fileInput.click(); }

  fileInput.addEventListener("change", () => {
    const file = fileInput.files && fileInput.files[0];
    if (!file) return;
    const reader = new FileReader();
    reader.onload = () => {
      photoSrc = String(reader.result || "");
      loadPhoto(photoSrc);
    };
    reader.readAsDataURL(file);
  });

  controls.addEventListener("click", event => {
    const button = event.target.closest("button[data-action]");
    if (!button) return;
    const action = button.dataset.action;
    if (action === "photo") choosePhoto();
    if (action === "name") {
      const answer = window.prompt("Name to write in drones (empty for none):", name);
      if (answer !== null) setName(answer);
    }
    if (action === "replay") {
      showTime = 0;
      rockets = []; sparks = []; flashes = [];
      nextFireworkAt = fireworkTime;
    }
    if (action === "save") savePortrait();
    if (action === "sound") {
      if (soundEnabled && soundtrack && soundtrack.paused) {
        startSoundtrack();
      } else {
        soundEnabled = !soundEnabled;
        storage.set("drone-show-song-v2", soundEnabled ? "on" : "off");
        updateSoundButton();
        if (soundEnabled) startSoundtrack();
        else stopSoundtrack();
      }
    }
  });

  canvas.addEventListener("pointerdown", () => {
    showTime = 4.8;
    markActivity();
  });

  window.addEventListener("pointerdown", event => {
    const volumeButton = event.target.closest('#controls button[data-action="sound"]');
    if (soundEnabled && !volumeButton) startSoundtrack();
  }, true);

  function markActivity() {
    lastActivity = performance.now();
    controls.classList.remove("quiet");
  }
  window.addEventListener("pointermove", markActivity, { passive: true });
  window.addEventListener("pointerdown", markActivity, { passive: true });
  window.addEventListener("keydown", event => {
    const tag = (event.target && event.target.tagName || "").toLowerCase();
    if (tag === "input" || tag === "textarea" || event.altKey || event.ctrlKey || event.metaKey) return;
    const key = event.key.toLowerCase();
    if (key === "u") choosePhoto();
    if (key === "n") {
      const answer = window.prompt("Name to write in drones (empty for none):", name);
      if (answer !== null) setName(answer);
    }
    if (key === "r") {
      showTime = 0; rockets = []; sparks = []; flashes = []; nextFireworkAt = fireworkTime;
    }
    if (key === "s") savePortrait();
    if (key === "m") controls.querySelector('[data-action="sound"]').click();
  });

  window.addEventListener("dragover", event => event.preventDefault());
  window.addEventListener("drop", event => {
    event.preventDefault();
    const file = event.dataTransfer && event.dataTransfer.files && event.dataTransfer.files[0];
    if (!file || !file.type.startsWith("image/")) return;
    const reader = new FileReader();
    reader.onload = () => { photoSrc = String(reader.result || ""); loadPhoto(photoSrc); };
    reader.readAsDataURL(file);
  });

  function animate(now) {
    const dt = Math.min(0.05, Math.max(0, (now - lastFrame) / 1000));
    lastFrame = now;
    showTime = (showTime + dt) % 27;
    advanceFireworks(dt);
    drawScene(ctx, showTime, true);
    if (now - lastActivity > 2800) controls.classList.add("quiet");
    requestAnimationFrame(animate);
  }

  resize();
  updateSoundButton();
  loadPhoto(photoSrc);
  if (soundEnabled) startSoundtrack();
  requestAnimationFrame(animate);
})();


