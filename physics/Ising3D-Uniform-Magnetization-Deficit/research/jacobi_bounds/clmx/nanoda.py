"""Replay a Lean export through the Rust kernel bundled with this toolchain."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile


def main():
    source = Path(sys.argv[1]).resolve(strict=True)
    with tempfile.TemporaryDirectory() as tmp:
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps(dict(
            use_stdin=False, export_file_path=str(source),
            permitted_axioms=["propext", "Quot.sound", "Classical.choice"],
            unpermitted_axiom_hard_error=True, num_threads=8,
            nat_extension=True, string_extension=True)))
        result = subprocess.run(["nanoda_bin", config])
        sys.exit(result.returncode)


if __name__ == "__main__":
    main()
