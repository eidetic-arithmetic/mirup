# Checkers and search programs

The checkers use exact integer or rational arithmetic and share no code with the Lean development. `bash scripts/verify.sh --checks-only`, run from the repository root, compiles and runs all of them. The generators use floating point and are not trusted. No generator is needed to check a proof. Keep assertions enabled.

| Directory | Contents | Paper |
|---|---|---|
| `comparison-trees/` | `verify.py` and `audit.cpp` replay the trees for ceilings 2–6 in `formal/data/`. `generate.py` with `fast.cpp` searches for such trees | Section 3 |
| `comparison-trees/ceiling-seven/` | `replay.cpp` and `audit7.cpp` replay the ceiling-seven tree in `formal/data7/`. `discovery/` holds the search programs | Section 3 |
| `two-discard/` | `verify.cpp` checks `formal/data/pair.cert`, and `gen.cpp` generated it. `barrier.py` checks the 13-size instance | Appendix A, Section 5 |
| `profile-boxes/` | Certificates for Π(7,3), Π(3,5) and Π(3,6), stored as `box-L-r.json`, with two checkers and their generator. `to_lean.py` converts the last two to the text format in `formal/data/` | Appendix A, Section 4 |
| `explicit-counterexample/` | `verify_gap.py` checks the bin catalogue and the final packing, and computes K, N and d | Appendix B |
| `greedy-search/` | `search.cpp` looks for instances that defeat greedy packing at ceilings 8–10. `samples9` and `samples10` are sampled output. This is exploratory and proves nothing | Section 9 |

## Generators

```sh
# Trees for ceilings 5 and 6 (NumPy), in comparison-trees/
g++ -O3 -march=native -shared -fPIC fast.cpp -o fast.so
python3 generate.py 5

# Profile certificates (NumPy), in profile-boxes/. Writes new-3-6.json
g++ -O3 -march=native -shared -fPIC box.cpp -o box.so
python3 generate.py 3 6

# Ceiling seven, in comparison-trees/ceiling-seven/discovery/
g++ -O3 -march=native -std=c++17 -fopenmp prefix.cpp -o prefix
g++ -O3 -march=native -std=c++17 -fopenmp gen.cpp -o gen
g++ -O3 -march=native -std=c++17 -fopenmp direct.cpp -o direct
./prefix
./gen 220 0 pass1.dat < targets > difficult
./direct 15000 2 pass2.dat < difficult > unresolved
```

Results can vary with the compiler and with the order of parallel work. A failed search has no mathematical meaning. The distributed ceiling-seven tree combines successful runs of several search variants.
