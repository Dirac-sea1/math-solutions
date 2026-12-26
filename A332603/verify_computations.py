"""Recompute the ternary histories and verify the finite certificates offline.

Supported use: python -I -B -X utf8 verify_computations.py
Inputs and expected output files must remain together in the extraction.
"""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

BASE = Path(__file__).resolve().parent
TABLE = "6de30f2439a64b8941321e938a2fddbd4867e50c850ee8d6ad0c6cb0905469b5"
SOURCES = {
    "checks/barrier.py": "fcba08056bfc401f4986e6df9e78c9afccd1980e73203ee69bcad32fe2484094",
    "checks/endpoints.py": "a859863962bad9374c3d572a0e64d0b084739e7ab98e9072c070c2ca2da97b66",
    "checks/excursion.py": "e4d511db3f7f44fbc0e2efed4d4534c9c958acf9205636ac8fb2eb3b0e0a1ef9",
    "checks/front.py": "dcd08de55c9967959e4205e407bf66e6521852424b210ebf4c1893ae44237048",
    "checks/frozen.py": "00ea2642602cb918385abad5607132fefa3a4124aba318ecda51d32005125680",
    "checks/gaps.py": "4251ee4936b90d6f6c46f2c9f389138f4311e777ce9b0737a302cb4fdb24494f",
    "checks/marked.py": "80e875cf1c65c6fb1922d37351a3a00ee4884db31f3784f60b52af81b65c1778",
    "checks/regenerate.py": "8c97178fe6d30c0412d343953f0cd1acedfa37b3b64641e84b0f8c2630a2ed8b",
    "checks/seed20.py": "4dfdf9d6c6072e321eff94af9a970c714045e0a7665f120490ff69e9a8d3122f",
    "checks/tie_bits.py": "023f75dec5e52f2cf86b8ddf5645e0db638f71ab92fa342b10ae3278a8539f9a",
    "checks/ties.py": "32f567ddc2bd99d5d2d552222c2ca27ab2fe6544f62f6d200e9f305f9653941e",
    "results/barrier.txt": "39364dcbf48d96c310b8310d82d99e1abd599162bc3e375a51f656ae272827c5",
    "results/endpoints.txt": "106ea74eb57e58c15b0df5209722a98e1df31ed04efe70101a68efcaa2a65449",
    "results/excursion.txt": "21e71211052e11d96093d22e1db11b0b230b5c123626c5d65172cb615343cf20",
    "results/front.txt": "da83f430d91de8b817263beb2ebfe7d268c68c9a6ccf6a906195786c2208fa83",
    "results/frozen.txt": "81fac4920538a1c0cbc2fac9c77448d8a0765072b89f17dd5a8ffa404c7aac3e",
    "results/gaps.txt": "960ef390e0b9d734f8e13c7bd0ccbe9961c7b55673758bb371679d0598930e5c",
    "results/marked.txt": "37809725df791a94da08d7e12250593eb24e6f96ecb8857b53fe85e1aeabe85f",
    "results/seed20.txt": "7ec91ce044e2051e7b48d96756d5a68f7de46b9aee54e3bf7b8811c26c3d1c15",
    "results/tie_bits.txt": "ee7116f9539b4dd249b544675e84496a5b65a48d2f570064e07c56ab5ef99f6f",
    "results/ties.txt": "8c4e9842604c582589870357ba2a0648d649d7c759d29d2d2bf9abacf57ca377"
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def checked(name, expected):
    path = BASE / name
    require(path.resolve() == path and path.is_file(), "Expected an ordinary file " + name)
    data = path.read_bytes()
    require(sha256(data).hexdigest() == expected, "Input mismatch in " + name)
    return data


def run(name, stdin):
    job = subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", str(BASE / name)],
                         cwd=BASE, input=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    require(job.returncode == 0 and not job.stderr,
            name + " failed\n" + job.stderr.decode("utf8", "replace")[-1200:])
    return job.stdout


def main():
    require(__debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode,
            "Use python -I -B without optimization.")
    data = {name: checked(name, digest) for name, digest in SOURCES.items()}
    table = run("checks/regenerate.py", b"")
    require(sha256(table).hexdigest() == TABLE, "Unexpected regenerated A332603 data")
    print("PASS first 1000 words and exact source-table digest", flush=True)
    jobs = [name for name in data if name.startswith("checks/") and name != "checks/regenerate.py"]
    require(len(jobs) == 10, "Unexpected number of checks")
    for name in sorted(jobs):
        stem = Path(name).stem
        payload = table if stem in {"barrier", "endpoints", "seed20", "tie_bits", "ties"} else b""
        actual = run(name, payload).replace(b"\r\n", b"\n")
        require(actual == data["results/" + stem + ".txt"], "Unexpected output in " + name)
        print("PASS", name, flush=True)
    print("PASS all ten finite checks. The genuine positive-cut condition remains open.")


if __name__ == "__main__":
    main()
