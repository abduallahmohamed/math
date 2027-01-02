// Headless check. Run with Node and Playwright, using an installed Chrome.
const {chromium} = require('playwright');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');

(async () => {
  const browser = await chromium.launch({channel:'chrome',headless:true});
  try {
    for (const [width,height] of [[1440,900],[390,844],[812,375]]) {
      const page = await browser.newPage({viewport:{width,height}, reducedMotion:'reduce'});
      const errors = [];
      page.on('pageerror', e => errors.push(e.message));
      await page.setContent(fs.readFileSync(path.join(__dirname,'simulator.html'),'utf8'));
      await page.waitForFunction(() => !dirty, null, {timeout:5000});
      assert.deepEqual(errors,[]);
      assert.equal(await page.evaluate(() => playing), false);
      assert.equal(await page.evaluate(() => document.body.scrollWidth <= innerWidth),true);
      if (width === 1440 && process.argv[2]) await page.screenshot({path:process.argv[2]});
      for (const name of ['orbit','roll','both']) {
        await page.click('[data-mode="'+name+'"]');
        const result = await page.evaluate(() => {
          const q = {...dust[focus]}, start = {...q};
          advance(q, .03);
          const [x,y,z] = point(q);
          const error = Math.abs(Math.hypot(Math.hypot(x,y)-1,z)-eps*q.r);
          const changes = [q.a !== start.a,q.b !== start.b];
          advance(q, -.03);
          return {changes,error,reverse:Math.hypot(q.a-start.a,q.b-start.b)};
        });
        assert.deepEqual(result.changes,[name!=='orbit',name!=='roll']);
        assert.ok(result.error < 1e-12 && result.reverse < 1e-12);
      }
      await page.click('#ride');
      assert.equal(await page.evaluate(() => riding),true);
      await page.click('#home');
      assert.equal(await page.evaluate(() => riding),false);
      await page.click('#info');
      assert.ok(await page.isVisible('#notes'));
      await page.click('#close');
      await page.click('#play');
      await page.waitForFunction(() => dust[0].a > .66, null, {timeout:3000});
      await page.click('#play');
      assert.deepEqual(errors,[]);
      console.log(width,height,'passed');
      await page.close();
    }
  } finally { await browser.close(); }
})().catch(e => {console.error(e); process.exitCode=1});
