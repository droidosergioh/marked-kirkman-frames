# Reproducing two construction searches

The proof requires the small tables supplied with the manuscript. Each is a positive certificate. The search programs here illustrate how to recover two of the ingredients independently. The impossibility at (2,4) follows from the proof in Section 2 and also has an independent 64-class enumeration in [exception.py](exception.py). Failure of a search proves nothing.

## The colored tables in Section 5

A class missing one of four groups has four status patterns. For each of its three groups and two statuses it has two assignments of labels. A six-bit mask describes the 64 possibilities. The following program uses a nonnegative multiplicity for each hole and mask, with the multiplicities adding to 2b for each hole. For every color and each potential triple it also uses a binary variable. Each cross-group pair in each color must appear once. The total multiplicity of each triple over the classes equals its multiplicity over the colors. These two equal multisets of triples admit an immediate matching.

One class is fixed by relabeling points. The colors are ordered so that color zero contains a particular triple from that class. A final test expands each mask and checks the partial classes and the pair lists by color.

The search needs the optional Python package `ortools`. With OR-Tools 9.15.6755, seed 632 and one worker, these commands reproduced the two supplied JSON files exactly.

```sh
for b in 2 3
do
  python3 -I -B -O search/colors.py "$b" > "candidate-$b.json"
  cmp "candidate-$b.json" "certificates/color$b.json"
done
```

## The 34-group frame in Appendix G

The ordinary groups are indexed by a bundle in the cyclic group of order 11 and a trit. Initially forget the trit and search on 11 bundles of four coarse labels, plus one group of four fixed points. Two classes with fixed hole have predetermined short orbits, each leaving one triple representative to find. In each of two classes with moving hole, use six triples of weight three and 26 of weight one. The weights indicate how many times a coarse incidence occurs in that class. The six heavy triples use an affine transversal with three suffixes, as explained in the manuscript.

[project.cpp](search/project.cpp) shuffles entries within a row and status, preserving the required multiplicities. It distinguishes projected edges using the difference between bundles, up to simultaneous translation, and the labels at the endpoints. Edges within a bundle and those to the fixed group have special capacities. The score is total excess over these capacities. A temperature schedule occasionally admits an uphill step. A score of zero satisfies the projection constraints. It need not lift.

[lift.py](search/lift.py) assigns a trit to each occurrence of a point in a light triple. The differences of these trits on repeated edges are constrained to use the required residues once each. Within a bundle the difference zero is forbidden. Alignments fix some redundant trits. The script checks the fully expanded incidence structure before returning any result.

This is a fixed search with seed 14371915, 610000 steps per restart and a cap of 540 restarts. It prints the eleventh zero-score projection. With GCC 13 and the PyPI distribution `python-sat` 1.9.dev27 using its CaDiCaL 1.9.5 backend, these commands reproduced the projection and lifted design byte for byte.

```sh
c++ -O3 -std=c++17 search/project.cpp -o project
./project > projection.txt
cmp projection.txt search/projection.txt
python3 -I -B -O search/lift.py projection.txt > result.json
cmp result.json certificates/2-34.json
```

The projection is included for anyone wanting to run only the second step. It contains no trit assignments. Each line gives the class, the weight and the three coarse labels. The C++ search reads no file. The optional search programs can produce different answers with other floating-point libraries or solver versions. The certificate checks use integer arithmetic throughout and require neither optimizer.

## Other ingredients

The cyclic cases use the strong starter identities of Appendix H. An effective search assigns one pair to each required positive difference, scores repeated endpoints and repeated or forbidden sums, and partitions the uncovered marked labels into triples with distinct signed differences. Signed representatives in Appendix D use a separate small assignment problem on positions and square classes. Appendices E and F use projected triples with weights one and three followed by a trit assignment. In each case the final objects are included and checked directly. The package does not claim to replay every exploratory search.
