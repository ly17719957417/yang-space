/* 星渊大陆 PWA service worker
   作用域：本文件所在目录（GitHub Pages 上即 /yang-space/），
   只接管 adventure3d 相关请求，不影响洋的空间其他页面。
   策略：
   - 游戏页/图标/manifest：预缓存；页面走 network-first（有网拿最新版，
     没网用缓存，忽略 ?v= 查询串），静态资源 cache-first。
   - Three.js CDN：cache-first 运行时缓存，首次联网加载后可离线打开。 */
const VERSION = 'xingyuan-v4';
const CORE_CACHE = VERSION + '-core';
const CDN_CACHE = VERSION + '-cdn';
const CORE_ASSETS = [
  './adventure3d.html',
  './adventure3d.webmanifest',
  './icons/icon-192.png',
  './icons/icon-512.png',
  './icons/apple-touch-icon.png',
  './icons/icon.svg'
];
const CDN_HOSTS = ['cdn.jsdelivr.net', 'unpkg.com', 'wsrv.nl'];

self.addEventListener('install', (event) => {
  event.waitUntil(
    caches.open(CORE_CACHE)
      .then((cache) => Promise.all(
        // 逐个缓存、单个失败不拖垮整个安装（如 Pages 上 PNG 图标 404 时）
        CORE_ASSETS.map((u) => cache.add(u).catch(() => null))
      ))
      .then(() => self.skipWaiting())
  );
});

self.addEventListener('activate', (event) => {
  event.waitUntil(
    caches.keys()
      .then((keys) => Promise.all(
        keys.filter((k) => k.indexOf(VERSION) !== 0).map((k) => caches.delete(k))
      ))
      .then(() => self.clients.claim())
  );
});

self.addEventListener('fetch', (event) => {
  const req = event.request;
  if (req.method !== 'GET') return;
  const url = new URL(req.url);

  // Three.js 等 CDN 资源：cache-first，首次联网后离线可用
  if (CDN_HOSTS.indexOf(url.hostname) !== -1) {
    event.respondWith(
      caches.open(CDN_CACHE).then((cache) =>
        cache.match(req).then((hit) => {
          if (hit) return hit;
          return fetch(req).then((res) => {
            if (res && (res.ok || res.type === 'opaque')) cache.put(req, res.clone());
            return res;
          });
        })
      )
    );
    return;
  }

  // 只接管同源的游戏相关资源，其他页面（首页/贪吃蛇等）不插手
  if (url.origin !== self.location.origin) return;
  const path = url.pathname;
  const isGamePage = /\/adventure3d\.html$/.test(path);
  const isGameAsset = /\/adventure3d\.webmanifest$/.test(path) || /\/icons\/icon(-192|-512)?\.(png|svg)$/.test(path) ||
    /\/icons\/apple-touch-icon\.png$/.test(path);
  if (!isGamePage && !isGameAsset) return;

  if (isGamePage) {
    // network-first：有网永远玩最新版；离线回退缓存（忽略 ?v=）
    event.respondWith(
      fetch(req)
        .then((res) => {
          if (res && res.ok) {
            const copy = res.clone();
            caches.open(CORE_CACHE).then((cache) => cache.put('./adventure3d.html', copy));
          }
          return res;
        })
        .catch(() => caches.match('./adventure3d.html', { ignoreSearch: true }))
    );
    return;
  }

  // 图标/manifest：cache-first，后台更新
  event.respondWith(
    caches.open(CORE_CACHE).then((cache) =>
      cache.match(req, { ignoreSearch: true }).then((hit) => {
        const network = fetch(req).then((res) => {
          if (res && res.ok) cache.put(req, res.clone());
          return res;
        }).catch(() => hit);
        return hit || network;
      })
    )
  );
});
