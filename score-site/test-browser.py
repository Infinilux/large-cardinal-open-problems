"""Optional browser regression test. Pass the URL of a served build and a
Playwright browser channel, e.g. python test-browser.py http://127.0.0.1:8741/ msedge.
"""

import math
import re
import sys
from itertools import pairwise
from urllib.parse import urljoin

from playwright.sync_api import expect, sync_playwright

url = sys.argv[1].rstrip("/") + "/"
browser = sys.argv[2] if len(sys.argv) > 2 else "chromium"


def exercise(page):
    errors = []
    page.on("pageerror", lambda exc: errors.append(str(exc)))
    page.goto(url)
    q = page.locator
    expect(q("#ranking-list")).to_have_attribute("aria-busy", "false", timeout=30000)
    records = page.request.get(urljoin(url, "score-data.json")).json()["records"]
    subjects = {row["subject"] for row in records}
    assert q("#subjects [data-subject]").count() == len(subjects) + 1, "Missing archive topics"
    expect(q("#stat-records")).to_have_text(str(len(records)))

    def count(n):
        expect(q("#ranking-count")).to_have_text(str(n))
        expect(q(".record")).to_have_count(min(24, n))

    def bars(rows):
        for level in range(1, 6):
            n = sum(r.get("difficulty") == level for r in rows)
            expect(q(f'#chart [data-band="{level}"] .bar-value')).to_have_text(str(n))

    count(len(records))
    bars(records)
    assert "unsolved" not in q("#status option").all_text_contents()
    assert q("#field option").all_text_contents().count("计算复杂性") == 1
    q('#subjects [data-subject="set-theory"]').click()
    chosen = [r for r in records if r["subject"] == "set-theory"]
    count(len(chosen))
    bars(chosen)
    q('#chart [data-band="4"]').press("Enter")
    filtered = [r for r in chosen if r.get("difficulty") == 4]
    count(len(filtered))
    bars(chosen)
    expect(q('#chart [data-band="4"]')).to_be_focused()
    assert "subject=set-theory" in page.url and "band=4" in page.url
    page.reload()
    count(len(filtered))
    expect(q('#chart [data-band="4"]')).to_have_attribute("aria-pressed", "true")
    q("#lang-en").click()
    count(len(filtered))
    assert not q("#chart").get_attribute("aria-pressed")
    expect(q("html")).to_have_attribute("lang", "en")
    expect(q("#mode-difficulty")).to_have_text(re.compile("Difficulty", re.IGNORECASE))
    q("#mode-actual").click()
    count(len(chosen))
    limits = [0, 2.5, 3, 3.5, 4, 6]
    for low, high in pairwise(limits):
        n = sum(r["total"] is not None and low <= r["total"] < high for r in chosen)
        expect(q(f'#chart [data-band="{low}"] .bar-value')).to_have_text(str(n))
    q('#subjects [data-subject=""]').click()
    for gate in ["yes", "pending", "no"]:
        amount = sum(r["over_threshold"] == gate for r in records)
        target = q('#priorities [data-band="' + gate + '"]')
        expect(target).to_contain_text(str(amount))
        target.click()
        count(amount)
        expect(target).to_have_attribute("aria-pressed", "true")
        assert "band=" + gate in page.url
    q('[data-band="range"]').click()
    count(sum(r["total"] is None and r["over_threshold"] is not None for r in records))
    assert all(t == "—" for t in q(".rank-num").all_text_contents())
    q(".record summary").first.click()
    expect(q(".reason-num").nth(3)).to_have_text(re.compile("0–[23]"))
    expect(q(".detail-score-row>div").nth(3)).to_contain_text("Range")
    q("#mode-selection").click()
    q('#priorities [data-band="yes"]').click()
    count(sum(r["selection_score"] is not None and r["selection_score"] >= 4.2 for r in records))
    q('[data-band="unknown"]').click()
    count(sum(r["selection_score"] is None for r in records))
    q("#lang-zh").click()
    q("#reset").click()
    count(len(records))
    expect(q("#priorities")).to_be_hidden()
    q("#search").fill("无此结果xxxxx000499")
    count(0)
    q(".state-message button").click()
    count(len(records))
    q("#sort").select_option("easy")
    expect(q(".record .level-tag").first).to_contain_text("基础")
    q("#reset").click()
    q("#next").click()
    expect(q("#page-label")).to_contain_text("2 / " + str(math.ceil(len(records) / 24)))
    q('#subjects [data-subject="inner-models"]').click()
    expect(q("#page-label")).to_contain_text("1 / ")
    q("#reset").click()
    q(".record summary").first.click()
    expect(q(".record .proof-head button").first).to_be_visible()
    expect(q(".record .report").first).to_contain_text("重要性")
    q(".record .proof-head button").first.click()
    expect(q(".record .proof-display pre").first).to_be_visible(timeout=15000)
    q("#lang-en").click()
    expect(q(".record[open] .proof-display pre").first).to_be_visible()
    q("#lang-zh").click()
    q(".record[open] .compare-link").first.click()
    expect(q("#anchor-detail .compare-band")).to_be_visible()
    expect(q("#anchor-detail .record-axis")).to_have_count(5)
    colors = page.evaluate("""() => ['.benchmark-axis','.record-axis'].map(k=>
          getComputedStyle(document.querySelector('#anchor-detail '+k+' span')).backgroundColor)""")
    assert len(set(colors)) == 2, colors
    assert "compare=" in page.url
    page.reload()
    expect(q("#ranking-list")).to_have_attribute("aria-busy", "false", timeout=30000)
    expect(q("#anchor-detail .record-axis")).to_have_count(5)
    expect(q("#anchor-detail .compare-note")).to_contain_text("0.10")
    q('#anchor-rail [data-anchor="alon-zheng"]').click()
    expect(q("#anchor-detail .anchor-axis").nth(1)).to_contain_text("3.3")
    q("#anchor-detail .compare-close").click()
    expect(q("#anchor-detail .record-axis")).to_have_count(0)
    assert "compare=" not in page.url
    q("#anchor-detail .axis-notes summary").click()
    for item in q("#anchor-rail button").all():
        item.click()
        expect(q("#anchor-detail .axis-notes li")).to_have_count(5)
        expect(q("#anchor-detail .axis-notes")).to_have_attribute("open", "")
        expect(q("#anchor-detail .detail-top a").last).to_have_attribute(
            "href", re.compile("#" + item.get_attribute("data-anchor") + "$")
        )
    q('#scale [data-anchor="ms"]').click()
    expect(q("#anchor-detail")).to_contain_text("Malliaris")
    expect(q("#anchor-detail")).to_contain_text("4.70")
    q('#scale [data-anchor="huang"]').click()
    expect(q("#anchor-detail")).to_contain_text("4.24")
    expect(q("#anchor-detail")).to_contain_text("达到 4.20")
    q('#scale [data-anchor="gkms"]').click()
    expect(q("#anchor-detail")).to_contain_text("未达 4.20")
    expect(q("#anchor-detail a").first).to_have_attribute("href", re.compile("^https://"))
    for fragment in ["#benchmarks", "#record-set-054", "#record-magidor-i0-nonlimit"]:
        page.goto(url + fragment)
        page.reload()
        expect(q("#ranking-list")).to_have_attribute("aria-busy", "false", timeout=30000)
        expect(q(fragment)).to_be_in_viewport(timeout=10000)
        if fragment.startswith("#record-"):
            expect(q(fragment)).to_have_attribute("open", "")
        if fragment == "#record-set-054":
            expect(q(fragment + " .detail-score-row>div").nth(2)).to_contain_text("4.232")
            expect(q(fragment + " .detail-score-row>div").nth(3)).to_contain_text("3.8064")
    assert not errors, errors


with sync_playwright() as p:
    engine = getattr(p, browser) if browser in ["chromium", "firefox", "webkit"] else p.chromium
    with engine.launch(**({"channel": browser} if browser in ["msedge", "chrome"] else {})) as driver:
        page = driver.new_page(viewport={"width": 1366, "height": 900}, reduced_motion="reduce")
        exercise(page)
        for width in (320, 375, 430, 768, 1024, 1440):
            page.set_viewport_size({"width": width, "height": 850})
            for lang in ("en", "zh"):
                page.locator("#lang-" + lang).click()
                assert page.evaluate("document.documentElement.scrollWidth <= innerWidth"), (width, lang)
                for selector in [
                    ".mast-inner",
                    "#subjects",
                    "#chart",
                    "#scale",
                    "#filters",
                    ".record[open]",
                    "#benchmarks",
                ]:
                    box = page.locator(selector).first
                    assert box.evaluate("el=>el.scrollWidth<=el.clientWidth+1"), (width, lang, selector)
                assert page.evaluate("""() => {
                    const hero = document.querySelector('.intro').getBoundingClientRect();
                    const knot = document.querySelector('#knot .wire').getBoundingClientRect();
                    return knot.top>hero.top && knot.bottom<hero.bottom
                }"""), (width, lang, "diagram")
        print("Browser checks passed for", browser)
