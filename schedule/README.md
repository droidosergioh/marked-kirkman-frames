# [Four teams of twelve](Schedule-48.pdf)

The first page is for the facilitator. Print one-sided on A4 in landscape, use a separate table for each number and put three chairs at each table. Cut along the lines in the remaining pages and give out one card per person. Announce each round to everyone. The top line on a card is the round and the number underneath is the table. An R means that the participant rests. No names are stored here.

| Team | Participants | Designated | Rest rounds |
|---|---|---|---|
| A | 01–12 | 01–06 | 1, 5, 9, 13, 17, 21 |
| B | 13–24 | 13–18 | 2, 6, 10, 14, 18, 22 |
| C | 25–36 | 25–30 | 3, 7, 11, 15, 19, 23 |
| D | 37–48 | 37–42 | 4, 8, 12, 16, 20, 24 |

Number the tables 01 through 12. Each participant plays 18 rounds and meets each of the 36 people on the other teams once. Every active table has three teams represented. Each round has three tables with three designated people and nine tables with one designated person.

Team A uses fixed tables during its active rounds. Its participants can remain at the same station when active, which can help if a team needs to use twelve fixed pieces of equipment. They must vacate these tables during their breaks. Team members from B, C and D each visit all twelve tables, six twice and six once. No one in these three teams repeats a table on consecutive active visits, even across a break or between the last and first visits.

## Seating constraints

Under the four-team rules, two people on different teams are simultaneously active in 12 rounds. They have to meet just once. They cannot both have fixed tables, since they would then meet 12 times or zero times. Hence all participants with a fixed table must be on the same team. The plan attains the upper bound of twelve.

In the 48-person plan, three consecutive active rounds cannot be avoided for every team. During the first three rounds at most three teams can take a break. The fourth must play all three. Rotating breaks attains this bound.

## How the labels correspond to the paper

The [input CSV](Four-teams-of-twelve.csv) uses zero-based labels. The printable plan adds one to each label, reorders the rounds and assigns triples to tables. The [permutations](plan-48.json) specify the zero-based source round in `order` and the zero-based positions of the triples within each source round in `tables`. No triple or partition into rounds has changed. See the [mathematical proof](../paper/main.pdf) for the underlying design.

## Reproduce the checks

Python 3.10+ and Poppler with `pdftotext` suffice for verification. Building the PDF also uses pdfLaTeX with the Helvetica, geometry, xcolor and eso-pic packages. From this directory use an unused output name for the reconstructed copy.

```sh
python3 -IBO check.py
python3 -IBO make.py regenerated
python3 -IBO check.py regenerated
```

The checker reads text positions from the actual PDF, reconstructs the schedule independently of the two permutations and compares the rounds with the CSV. This plan assumes full attendance. It has not been tested with participants.
