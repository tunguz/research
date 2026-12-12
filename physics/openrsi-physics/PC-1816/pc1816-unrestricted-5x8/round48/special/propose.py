"""Optional floating-point discovery with Round 44 dependencies."""

import gzip
import json
from tempfile import TemporaryDirectory
from verify import HERE, loss, search, whole
import dual


if __name__ == "__main__":
    records = []
    with TemporaryDirectory() as directory:
        for line in search(directory):
            problem = whole(line)
            proof = dual.propose(*problem)
            loss.verify(*problem, proof)
            records.append((line, ["joint", proof]))
    raw = json.dumps(records, separators=(",", ":")).encode()
    (HERE / "loss.json.gz").write_bytes(gzip.compress(raw, mtime=0))
