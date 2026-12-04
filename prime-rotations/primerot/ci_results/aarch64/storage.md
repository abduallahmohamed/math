max Frobenius error over 10000 random rotations

| eps | int-quat K | its max err | bits (signed) | bits (canonical q~-q) | smallest-3 b | its max err | bits (3b+2) | float32 quat (bits, max err) | cube index |
|---|---|---|---|---|---|---|---|---|---|
| 1e-02 | 256 | 9.995e-03 | 40 | 39 | 9 | 9.803e-03 | 29 | 128, 1.30e-07 | 5, exact for 24 rotations only |
    rational matrix at the same K: max reduced denominator 65923 -> 9 x 18 + 17 = 179 bits; Q1.30 quaternion: 128 bits, max err 2.51e-09
| 1e-03 | 2550 | 9.996e-04 | 52 | 51 | 13 | 5.544e-04 | 41 | 128, 1.30e-07 | 5, exact for 24 rotations only |
    rational matrix at the same K: max reduced denominator 6506403 -> 9 x 24 + 23 = 239 bits; Q1.30 quaternion: 128 bits, max err 2.51e-09
| 1e-04 | 25214 | 9.914e-05 | 64 | 63 | 16 | 7.753e-05 | 50 | 128, 1.30e-07 | 5, exact for 24 rotations only |
    rational matrix at the same K: max reduced denominator 635788553 -> 9 x 31 + 30 = 309 bits; Q1.30 quaternion: 128 bits, max err 2.51e-09
| 1e-05 | 257601 | 9.988e-06 | 76 | 75 | 19 | 9.740e-06 | 59 | 128, 1.30e-07 | 5, exact for 24 rotations only |
    rational matrix at the same K: max reduced denominator 66358702641 -> 9 x 37 + 36 = 369 bits; Q1.30 quaternion: 128 bits, max err 2.51e-09
| 1e-06 | 2643022 | 9.813e-07 | 92 | 91 | 23 | 6.055e-07 | 71 | 128, 1.30e-07 | 5, exact for 24 rotations only |
    rational matrix at the same K: max reduced denominator 6985569495867 -> 9 x 44 + 43 = 439 bits; Q1.30 quaternion: 128 bits, max err 2.51e-09
