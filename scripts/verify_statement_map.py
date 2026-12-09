"""Check the statement map and the index of the article against each other.

`verification/article-index.tsv` is the index of formal results of the article:
entry `L n`, source module and declaration name. `verification/statement-map.tsv`
lists the numbered statements of the article with the declarations that state
them. The compiled declarations themselves are checked by StatementAudit.lean.
"""
from pathlib import Path
import csv
import re

root = Path(__file__).resolve().parents[1]
with (root / "verification/article-index.tsv").open(encoding="utf-8") as stream:
    index = list(csv.DictReader(stream, delimiter="\t"))
if [row["entry"] for row in index] != [f"L{i}" for i in range(1, len(index) + 1)]:
    raise SystemExit("The index entries are not numbered L1, L2, ... in order.")
indexed = [f"{row['module']}/{row['declaration']}" for row in index]
if len(set(indexed)) != len(indexed):
    raise SystemExit("Two index entries name the same declaration.")

with (root / "verification/statement-map.tsv").open(encoding="utf-8") as stream:
    rows = list(csv.DictReader(stream, delimiter="\t"))
kinds = {"lemma", "theorem", "corollary", "assumption", "remark", "proposition"}
section, item = 0, 0
for row in rows:
    match = re.fullmatch(r"(\d+)\.(\d+)", row["number"])
    if not match or row["kind"] not in kinds:
        raise SystemExit(f"Invalid statement-map row {row['number']}.")
    number = (int(match.group(1)), int(match.group(2)))
    if number not in {(section, item + 1), (section + 1, 1)}:
        raise SystemExit(f"Statement {row['number']} is out of sequence.")
    section, item = number
if len({row["label"] for row in rows}) != len(rows):
    raise SystemExit("Two numbered statements share a label.")
for row in rows:
    entries = row["declarations"].split()
    if not entries or (set(entries) - set(indexed)):
        raise SystemExit(f"Missing index entry for statement {row['number']}: {set(entries) - set(indexed)}")
print(f"Matched {len(rows)} numbered items to the index of {len(indexed)} declarations.")
