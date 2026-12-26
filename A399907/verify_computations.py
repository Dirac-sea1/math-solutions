"""Run the six finite checks and compare them with the recorded results."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

BASE = Path(__file__).resolve().parent
SOURCES = {
    "checks/check_base.py": "855a7be17c87f483395b419af6c0071b5febe109c47992e85279ad6f7642672e",
    "checks/check_certificate.py": "bb9850d4aeb4a49e85f7188a95f38058040ed8817d47ac7acb690da2d1e450f5",
    "checks/check_deviation.py": "d0846a116c4347ab3c080547852c6f555d8335b31b131174cbc1e8e25e29ace3",
    "checks/check_linear.py": "d2a705b017dacf5d57db3627119d59d270ae9a7eb2eb2f664e19d27891b42200",
    "checks/check_moving.py": "7db2a51dbe2fd226e4f8b2bd52c4c6f4ecd765b374ac5d7ac527e0efd9c618c5",
    "checks/stress_moving.py": "da2577444941eb90ab17f704832cffcb523760b5dc4b62e3148ff07879db48a6",
    "proof/FiniteSeed.lean": "c946299433f5ed525533f24c7abf91775dffe6274daafc9c6eedd2056b519f39",
    "results/check_base.json": "8e113faddca3e60335c6bf7e5fe411a25bd318548fee6c3e326a4347f2937966",
    "results/check_certificate.json": "9aaf9f7d3231c8ac100a7f24bef62a472364f2ac505d4477eba6bc7125fb3a2e",
    "results/check_deviation.json": "cb5652a34ab6b8f8f552769357cf95d3d26c8bf46f1e32d0270d605b3c12e413",
    "results/check_linear.json": "5b8b977b64f110aaa19bb45b4ec513d7aba588ca9a160a8af2c9372a4c18e9c8",
    "results/check_moving.txt": "3f59ce566c93ec3a9b6c39372297eb8aba12b7498da4640cde9926ae8e5cc025",
    "results/stress_moving.txt": "764ab851ea3c7bffc57f4cb12661766d0d0a2220a77fde82310b47d1a0a08e30"
}


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def checked(rel, expected):
    p = BASE / rel
    require(p.resolve() == p and p.is_file(), f"Expected an ordinary file {rel}")
    data = p.read_bytes()
    require(sha256(data).hexdigest() == expected, f"Changed input {rel}")
    return data


def main():
    require(__debug__ and sys.flags.isolated and sys.dont_write_bytecode,
            "Run with python -I -B and assertions enabled")
    values = {n: checked(n, h) for n, h in SOURCES.items()}
    for name in sorted(n for n in values if n.startswith("checks/")):
        script = BASE / name
        result = "results/" + script.stem
        result += ".txt" if script.stem in ("check_moving", "stress_moving") else ".json"
        job = subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", str(script)],
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=BASE,
                             text=True, encoding="utf8")
        require(job.returncode == 0 and not job.stderr,
                f"{name} did not finish cleanly\n{job.stderr[-1000:]}")
        require(job.stdout == values[result].decode("utf8"), f"Unexpected output in {name}")
        print("PASS", name, flush=True)
    print("PASS all six finite checks. The uniform excess bound remains open.")


if __name__ == "__main__":
    main()
