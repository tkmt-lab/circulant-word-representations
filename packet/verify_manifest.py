"""Check the complete distribution, including the claim-to-evidence links."""
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parent
manifest = root / "MANIFEST.json"
entries = json.loads(manifest.read_text())["files"]
listed = {row["path"] for row in entries}
actual = set()
for path in root.rglob("*"):
    if path.is_symlink():
        raise ValueError(f"Unexpected symbolic link: {path}")
    if path.is_file() and path != manifest:
        actual.add(path.relative_to(root).as_posix())
if len(entries) != len(listed) or listed != actual:
    raise ValueError(f"Duplicate entries: {len(entries)-len(listed)}, missing: {listed-actual}, extra: {actual-listed}")
for row in entries:
    data = (root / row["path"]).read_bytes()
    if len(data) != row["bytes"] or hashlib.sha256(data).hexdigest() != row["sha256"]:
        raise ValueError(row["path"])
paper = (root / "paper.tex").read_text()
claims = json.loads((root / "claims.json").read_text())["claims"]
labels = re.findall(r"\\begin\{result\}\\label\{([^}]+)\}", paper)
if labels != [claim["latex_label"] for claim in claims]:
    raise ValueError("Theorem labels differ from the claim table")
for claim in claims:
    for path in [*claim["evidence"], claim["verification_report"]]:
        if path not in listed:
            raise ValueError(path)
    if "\\label{" + claim["section"] + "}" not in paper:
        raise ValueError(claim["section"])
print(f"{len(entries)} unique files checked; bytes and SHA-256 match; {len(labels)} linked theorems")

