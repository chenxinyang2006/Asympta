"""Optional Chromium smoke test against the running loopback service."""
import json
import os

from playwright.sync_api import expect, sync_playwright


def check(page):
    def analyzed():
        expect(page.locator('.status')).to_have_text('分析完成', timeout=15000)

    errors = []
    page.on('pageerror', lambda e: errors.append(str(e)))
    page.goto('http://127.0.0.1:' + os.getenv('PORT', '8765'))
    analyzed()
    expect(page.locator('.point .tag')).to_have_text('O(n log n)')
    page.locator('.bounds button').first.click()
    expect(page.locator('.point')).to_have_count(3)
    page.locator('.point').last.click()
    expect(page.locator('.point.chosen')).to_contain_text('循环步进')
    page.get_by_text('运行统计').click()
    expect(page.locator('dl')).to_contain_text('checks')
    page.locator('.help').click()
    page.get_by_title('关闭').click()
    for i, order in enumerate(['O(n1/2)', 'O(n2)', 'O(n)', 'O(n log n)', 'O(n)', '未知'], 1):
        page.locator('select').select_option(str(i))
        analyzed()
        expect(page.locator('.bounds .active .tag')).to_have_text(order)

    with page.expect_download() as download:
        page.locator('.footnote button').click()
    assert json.loads(download.value.path().read_text())['size'] == 'n'
    page.locator('.monaco-editor').first.click()
    page.keyboard.press('Control+a')
    page.keyboard.insert_text('void solve(int n){broken;}')
    expect(page.locator('.bounds button')).to_have_count(0)
    page.keyboard.press('Control+Enter')
    expect(page.locator('pre')).to_contain_text('broken')

    page.on('dialog', lambda dialog: dialog.accept())
    code = ('void tick();\nvoid run(int m){\n' + '  // text\n' * 40
            + '  for(int i=0;i<m;++i) {\n    /* 中文 */ tick();\n  }\n}')
    page.locator('input[type=file]').set_input_files(
        {'name': 'uni.cpp', 'mimeType': 'text/plain', 'buffer': code.encode()}
    )
    page.locator('.param input').first.fill('run')
    page.locator('.param input').last.fill('m')
    page.locator('.run').click()
    analyzed()
    expect(page.locator('.bounds button').last).to_contain_text('O(m)')
    page.locator('.bounds button').last.click()
    expect(page.locator('.pointHead')).to_contain_text('第 14 列')
    expect(page.locator('.focusWord')).to_have_text('tick')
    y = page.locator('.focusLine').bounding_box()['y']
    assert abs(y - page.locator('.bounds button.active').bounding_box()['y']) < 1
    page.locator('.reset').click()
    analyzed()
    expect(page.locator('.pointHead')).to_contain_text('O(n log n)')
    for width in (390, 1280):
        page.set_viewport_size({'width': width, 'height': 820})
        expect(page.locator('.run')).to_be_visible()
        assert page.evaluate('document.documentElement.scrollWidth <= innerWidth')
    assert not errors, errors


if __name__ == '__main__':
    with sync_playwright() as pw:
        browser = pw.chromium.launch(executable_path=os.getenv('CHROMIUM'))
        check(browser.new_page(viewport={'width': 1280, 'height': 790}))
        browser.close()
    print('UI smoke test passed')
