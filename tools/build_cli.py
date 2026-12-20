"""Build the standalone CLI deterministically from the current analyzer sources."""

import argparse
import hashlib
from io import BytesIO
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]


def build():
    stream = BytesIO()
    with ZipFile(stream, 'w') as bundle:
        entry = b"from asympta.__main__ import main\nmain()\n"
        files = sorted((ROOT / 'asympta').rglob('*.py'))
        entries = [(path.relative_to(ROOT).as_posix(), path.read_bytes()) for path in files]
        for name, data in [('__main__.py', entry), *entries]:
            info = ZipInfo(name)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            bundle.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    return stream.getvalue()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-o', '--output', type=Path, default=ROOT / 'asympta.pyz')
    path = parser.parse_args().output
    data = build()
    path.write_bytes(data)
    print(hashlib.sha256(data).hexdigest(), path)
