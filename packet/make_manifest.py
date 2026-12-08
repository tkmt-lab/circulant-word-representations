"""Write the distribution manifest to stdout, in relative path order."""
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parent
files = []
for path in sorted(root.rglob("*"), key=lambda p: p.relative_to(root).as_posix()):
    if path.is_symlink():
        raise ValueError(path)
    if path == root / "MANIFEST.json" or not path.is_file():
        continue
    data = path.read_bytes()
    files.append({"path": path.relative_to(root).as_posix(), "bytes": len(data),
                  "sha256": hashlib.sha256(data).hexdigest()})
coverage = "All regular files relative to packet root except MANIFEST.json itself. No symlinks."
print(json.dumps({"coverage": coverage, "files": files}, ensure_ascii=False, indent=2))
