"""Run the finite certificates and both independent cross-checks offline.

Python 3.13, standard library only. No claim here concerns the theorem for
arbitrary exponents. Read the written proof for that argument.
"""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

DIRECTORY = Path(__file__).resolve().parent / "verification"
DATA = "late-witnesses.txt"
FILE_HASHES = {
    "check_independent.py": "0de3ecaef1a565bc1b6a28b6cf64565eb4dc9cdd382671021df2195588ddc491",
    "check_witnesses.py": "c0e7f7cc711c3ef765c538a68cf796ee41cb445ffcc7a3676ba4f1cec0441fbd",
    "independent_terms.py": "ea48ac3bc644762702a5a8f199b9980b1e571ef90f1e66155e604b34ad377501",
    "late-witnesses.txt": "d114246d7d5173d528833deb71e22f17321beb2e2327edfe44b6f8f88886f18d",
    "late_check.py": "aaf8affa81da8a3efdda4c7b23ffde05f50c878f34852dc73acde91224fc7e52",
    "late_cycle.py": "8bf1108762ce99f970f0042c2440b3fc34aaf61fec1e68721454e1dc7536acd8",
    "late_inputs.py": "8e424455fc28905c44cd622ca98dee43a42e41cb8759f73a0f27fac1d77808cf",
    "late_widths.py": "065bdb4c8e617e619d817c1b6e0d8bd82e3fc2121a3e78cf0830bd6b9c0bef62",
    "serial_lifts.py": "a1ddad6c1f8f123c1a1066ed5f089fbe5821091783c763e50f4841020bb76fd0",
}


def verified_file(name):
    f = DIRECTORY / name
    if not f.is_file() or f.resolve() != f:
        raise RuntimeError(f"Expected an ordinary local file: {name}")
    contents = f.read_bytes()
    if sha256(contents).hexdigest() != FILE_HASHES[name]:
        raise RuntimeError(f"File hash mismatch: {name}")
    return contents


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    witnesses = verified_file(DATA)
    jobs = [
        ("serial_lifts.py", []),
        ("independent_terms.py", []),
        ("late_cycle.py", []),
        ("check_independent.py", []),
        ("late_inputs.py", []),
        ("late_check.py", [DATA]),
        ("check_witnesses.py", [DATA]),
        ("late_widths.py", []),
    ]
    for name, args in jobs:
        verified_file(name)
        result = subprocess.run(
            [sys.executable, "-I", "-B", "-X", "utf8", name, *args],
            cwd=DIRECTORY, stdout=subprocess.PIPE, check=True,
        )
        output = result.stdout.replace(b"\r\n", b"\n")
        if name == "late_inputs.py":
            if output != witnesses:
                raise RuntimeError("Reconstructed witnesses differ from the distribution")
            message = f"matched {len(witnesses.splitlines())} witnesses, SHA-256 {FILE_HASHES[DATA]}"
        else:
            message = output.decode("utf-8").strip()
        print(name, message, sep="\n", flush=True)
    print("PASS all eight finite checks")


if __name__ == "__main__":
    main()
