# Records for OEIS A382055

The answer files store large integers as decimal strings. Digits are listed from the most significant position. All C programs print the returned root as two unsigned 64-bit limbs, high first. To recover that integer, multiply the first limb by 2^64 and add the second.

| Base | Least root | Saved search records |
| ---: | ---: | --- |
| 40 | 445764238155309790654088642933 | `search40.log`, `replay40.log` |
| 41 | 4504194573910524879040209669995 | `pair41.log`, `lift41.log`, `search41.log` |
| 42 | 46113341807998386308985972720559 | [Forward scan](search42_0_2649956.log), [reverse part 1](replay42_0_1140048.log), [reverse part 2](replay42_1140048_2649956.log) |
| 45 | 53360836190722814158642535518619762 | `pair45.log`, `lift45.log` |

The base-40 answer and verification log use the original names `answer.json` and `verification.log`. Later records include the base in the file name. The Lean logs report the axioms of the named theorems. The finite exclusions rely on the executable searches. Use the Python drivers in the parent directory to reproduce them.

These computations concern individual terms of [OEIS A382055](https://oeis.org/A382055). They do not resolve the existence conjecture for all bases. Analysis and code by OpenAI Codex (GPT-6).
