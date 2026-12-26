"""Recompute the marker tests and verify the finite certificates offline.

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
    "checks/anchor.py": "0759055c0ebcc4fc20cdbc8cc319f07d746ad7c204d0da785ac19dcba8d961ae",
    "checks/blocks.py": "91dc1dc7e9c62ea267f22d0526ce8d3c86bdc7f75eb2e9bde8aabe233919bb43",
    "checks/deep.py": "b82711b5bf90b2c38f91878f52131c86db0f58fab899336c79edc0ed690f9354",
    "checks/equalities.py": "0c1db311ed32e22ce3ebb653f759bdf56e5dc5a3641184de163980c0ab5bbbb0",
    "checks/origins.py": "aeeae6e9298cafb3a9525074ef2759abfac6ab8d2a8cae054495b325e47398eb",
    "checks/origins_blocks.py": "727c463ce675bb6071996340d22187cda984aac19d418fc7fa1dd683d5ae1bb6",
    "checks/origins_tail.py": "9deeded03002379ddf7fb69c73d3142215a7675c06d0a93da476ed5ca072a813",
    "checks/physical.py": "145af5df08881e5456704b2f9143d8c6b5f4b5c6f4eff7b01d299b151c90b56f",
    "checks/planes.py": "338a4dcf001d624e65d3fd4c4ab59213128fac9297df79505bab6cdda7fd938e",
    "checks/regenerate.py": "8c97178fe6d30c0412d343953f0cd1acedfa37b3b64641e84b0f8c2630a2ed8b",
    "checks/renewal.py": "e7d973a69fd091942312c8ea3d7fa4d118de438516e3055ba59c39784a30327b",
    "checks/separation.py": "3961d153752fbdf564f41a50fcdea25f60127051026276f080f0948524ea7f17",
    "checks/witnesses.py": "b9b7ed3d4597c9846d45ae52439cf28980dac67d9552dcab974dbb5584aac006",
    "results/anchor.txt": "31538c492a4364b7dd534bc9c384d7f75abb4cc9f3b6b1ca68acef7a0b3780bc",
    "results/blocks.txt": "390d75dee1842d61cf53d5051615fc53a144463376ba7c13a4f9f416af35de37",
    "results/deep.txt": "f9b6d17ec4ac9420fbdcf18570e05d131a9b7c27b4979a3c993ffd2f3beb40c9",
    "results/equalities.txt": "40a5a72943a02d972b38df20017fa3e68d0d6138623db5559fbabff70b21f5d0",
    "results/origins.txt": "1b0d89308f574b9597b99538c56ad97e0be0c1359c2f1d389b693b4f948c1b79",
    "results/origins_blocks.txt": "6599ba995564934df50ceabf6ec63fbb71b29f0e59fb14c016a432187cf50719",
    "results/origins_tail.txt": "fbb05c31f4765d1bd78a88d798f67e44f4a8d6ea16ab66e11448759ea785736e",
    "results/physical.txt": "df7ae31b8d6a5f39f972db4075a346e38a4b4cfd1ec5c8e831349c7f0eb350de",
    "results/planes.txt": "8890a3af80f05e4a92fa830d6bbb3aabe6a25b01592cf9d4c10d70e992f6ea40",
    "results/renewal.txt": "46116a56e647523d3756a510fc19a54a3702a27ac7554207b324f3513fe1b6c7",
    "results/separation.txt": "f3bbbecbd185ba74761235bfe6f1017e85cbb7a15049c8221aa044fa7c971f51",
    "results/witnesses.txt": "2aab4a5366933a79232f523a1089edfd5c6e8377bca471cf98be1c543eb7e6ac"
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
    require(len(jobs) == 12, "Unexpected number of checks")
    for name in sorted(jobs):
        stem = Path(name).stem
        payload = table
        actual = run(name, payload).replace(b"\r\n", b"\n")
        require(actual == data["results/" + stem + ".txt"], "Unexpected output in " + name)
        print("PASS", name, flush=True)
    print("PASS all twelve finite checks. Both trajectory exclusions remain open.")


if __name__ == "__main__":
    main()
