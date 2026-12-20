import argparse
import json
import sys
from pathlib import Path

from . import analyze
from .frontend.clang import SourceError


def main():
    parser = argparse.ArgumentParser(description='Static execution-point upper bounds')
    parser.add_argument('action', choices=['analyze'])
    parser.add_argument('file')
    parser.add_argument('--entry', default='solve')
    parser.add_argument('--size', default='n')
    parser.add_argument('--json', action='store_true')
    parser.add_argument(
        '--seconds', type=float, default=30.0, help='analysis budget including Clang'
    )
    args = parser.parse_args()
    try:
        text = sys.stdin.read() if args.file == '-' else Path(args.file).read_text()
        out = analyze(text, args.entry, args.size, seconds=args.seconds)
    except (SourceError, OSError) as e:
        parser.error(str(e))
    if args.json:
        print(json.dumps(out, ensure_ascii=False))
    else:
        for line in out['lines']:
            for pt in line['points']:
                print(
                    f"{line['line']}:{pt['column']} {pt['kind']:12} {pt['expression']:16} {pt['reason']}"
                )
        print(out['stats'], file=sys.stderr)


if __name__ == '__main__':
    main()
