"""Check the core source files against the published Hexagon v2 manifest."""
from hashlib import sha256
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
manifest = root / 'verification/hexagon-v2.json'
checksums = json.loads(manifest.read_text(encoding='utf-8'))
for name, expected in checksums.items():
    actual = sha256((root / name).read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f'{name} differs from the public manifest')
print(f'All {len(checksums):,} published project files match.')
