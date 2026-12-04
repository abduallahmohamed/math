## ubuntu-24.04-arm (preliminary: shared CI VM, noisy)
Linux-7.0.0-1020-azure-aarch64-with-glibc2.39 | aarch64 | CPU: Architecture:                            aarch64 | cores: 4
compiler: clang: Ubuntu clang version 18.1.3 (1ubuntu1)
[before] 09:20:16 up 3 min,  0 user,  load average: 0.32, 0.14, 0.05
    PID %CPU     ELAPSED COMMAND
       2059 14.1       00:17 Runner.Worker
       2044  5.6       00:19 Runner.Listener
          1  1.6       03:42 systemd
       1956  1.1       03:30 hosted-compute-
       2245  1.1       00:02 python3
         52  0.4       03:42 pr/ttyAMA0
       1298  0.3       03:31 python3
        157  0.3       03:41 systemd-journal
[after] 09:21:12 up 4 min,  0 user,  load average: 0.73, 0.28, 0.11
    PID %CPU     ELAPSED COMMAND
       2059  3.8       01:13 Runner.Worker
       2044  1.5       01:15 Runner.Listener
          1  1.3       04:38 systemd
       1956  0.9       04:25 hosted-compute-
         52  0.3       04:38 pr/ttyAMA0
       1298  0.2       04:27 python3
       1974  0.2       04:25 provjobd1554362
        157  0.2       04:37 systemd-journal

    K=1e+08    max err=2.687e-08  err*K=2.687
784089 checks, 0 failures
ALL TESTS PASSED
[-DPR_NO_BUILTINS] ALL TESTS PASSED
[-DPR_NO_INT128] ALL TESTS PASSED
alt_reps tests: 442850 checks, 0 failures

cross-check: 20760 cases (15250 Q: qnorm+rotInt, 5510 P: qmul+qnorm)
  int128 text identical to Lean:        20760 / 20760
  int64 checked text identical to Lean: 18888 / 18888 (cases fitting int64)
  overflow correctly reported:          1872 / 1872 (cases beyond int64)
  failures: 0
CROSS-CHECK PASSED
Python oracle == Lean output (byte-identical)

Machine: Linux-7.0.0-1020-azure-aarch64-with-glibc2.39 | aarch64 | CPU: Architecture:                            aarch64 | cores: 4

Clock calibration (O2): 0.590 ns per dependent 64-bit multiply -> ~5.09 GHz effective (assuming 3-cycle MUL latency)


#### apply / 1M

| method | O2: median [95% CI] (min) |
|---|---|
| a_float_matrix | 0.958 [0.946, 0.979] (0.907) |
| a_double_matrix | 1.850 [1.764, 1.923] (1.664) |
| b_double_quat_sandwich_literal | 3.178 [3.110, 3.424] (3.088) |
| b_double_quat_rotate_fast | 2.941 [2.841, 3.055] (2.815) |
| c_double_quat_to_matrix_then_apply | 1.726 [1.607, 1.849] (1.582) |
| d_cube_generic_float | 1.077 [1.058, 1.111] (1.002) |
| d_cube_generic_double | 1.232 [1.139, 1.320] (1.085) |
| e_cube_generic_int32 | 1.001 [0.979, 1.038] (0.957) |
| d_cube_array_float | 0.644 [0.632, 0.671] (0.590) |
| d_cube_array_double | 1.284 [1.228, 1.303] (1.118) |
| e_cube_array_int32 | 0.645 [0.625, 0.662] (0.568) |
| f_intquat_int64 | 2.446 [2.364, 2.602] (2.297) |
| f_intquat_int64_div_N_to_double | 4.611 [4.588, 4.638] (4.569) |
| f_intquat_int64_checked | 5.681 [5.640, 5.749] (5.513) |
| g_ratmat_int64 | 2.298 [2.180, 2.433] (2.136) |
| h_fixedq130_matrix_int32 | 7.792 [7.785, 7.832] (7.771) |

#### apply / L1_2K

| method | O2: median [95% CI] (min) |
|---|---|
| a_float_matrix | 0.722 [0.722, 0.722] (0.720) |
| a_double_matrix | 1.429 [1.429, 1.429] (1.427) |
| b_double_quat_sandwich_literal | 2.905 [2.904, 2.905] (2.903) |
| b_double_quat_rotate_fast | 2.597 [2.597, 2.600] (2.595) |
| c_double_quat_to_matrix_then_apply | 1.431 [1.430, 1.432] (1.429) |
| d_cube_generic_float | 0.888 [0.888, 0.889] (0.887) |
| d_cube_generic_double | 0.889 [0.888, 0.889] (0.887) |
| e_cube_generic_int32 | 0.828 [0.828, 0.830] (0.826) |
| d_cube_array_float | 0.445 [0.445, 0.447] (0.445) |
| d_cube_array_double | 0.887 [0.887, 0.888] (0.886) |
| e_cube_array_int32 | 0.445 [0.445, 0.446] (0.445) |
| f_intquat_int64 | 2.005 [1.999, 2.008] (1.979) |
| f_intquat_int64_div_N_to_double | 4.421 [4.420, 4.422] (4.418) |
| f_intquat_int64_checked | 5.188 [5.188, 5.230] (5.160) |
| g_ratmat_int64 | 2.006 [2.005, 2.013] (1.980) |
| h_fixedq130_matrix_int32 | 7.664 [7.663, 7.666] (7.661) |

#### compose / L1_256

| method | O2: median [95% CI] (min) |
|---|---|
| double_matrix | 4.906 [4.905, 4.915] (4.904) |
| double_quat | 3.172 [3.171, 3.174] (3.170) |
| cube_struct | 4.375 [4.367, 4.393] (4.348) |
| cube_index_table | 0.477 [0.470, 0.478] (0.467) |
| int64_qmul | 4.206 [4.188, 4.210] (4.121) |
| int64_qmul_checked | 8.438 [8.341, 8.441] (8.334) |
| ratmat | 6.486 [6.472, 6.490] (6.434) |
| ratmat_checked | 18.079 [18.075, 18.091] (18.070) |
| ratmat_gcd_reduced | 101.461 [99.154, 102.101] (99.047) |
| fixedq130_qmul | 4.846 [4.816, 4.877] (4.784) |

#### compose / large_1M

| method | O2: median [95% CI] (min) |
|---|---|
| double_matrix | 7.541 [6.782, 10.514] (6.676) |
| double_quat | 3.729 [3.453, 4.333] (3.393) |
| cube_struct | 4.501 [4.489, 4.612] (4.468) |
| cube_index_table | 0.477 [0.471, 0.484] (0.469) |
| int64_qmul | 4.921 [4.651, 5.890] (4.560) |
| int64_qmul_checked | 9.043 [8.853, 9.944] (8.796) |
| ratmat | 8.649 [7.900, 11.744] (7.750) |
| ratmat_checked | 19.491 [19.161, 21.531] (18.922) |
| ratmat_gcd_reduced | 110.287 [110.006, 112.272] (109.905) |
| fixedq130_qmul | 14.511 [14.486, 14.589] (14.456) |

#### latency / chain_4080

| method | O2: median [95% CI] (min) |
|---|---|
| calib_int64_mul_chain | 0.590 [0.590, 0.590] (0.588) |
| double_matrix | 4.275 [4.275, 4.338] (4.273) |
| double_quat | 3.088 [3.088, 3.088] (3.077) |
| cube_struct | 5.443 [5.440, 5.444] (5.437) |
| cube_index_table | 1.780 [1.780, 1.784] (1.778) |
| int64_qmul | 3.970 [3.969, 3.973] (3.967) |
| int64_qmul_checked | 11.647 [11.604, 11.809] (11.541) |
| ratmat | 8.306 [8.287, 8.370] (8.271) |
| ratmat_checked | 19.069 [19.029, 19.200] (18.998) |
| ratmat_gcd_reduced | 56.374 [55.924, 57.065] (55.887) |
| fixedq130_qmul | 13.970 [13.855, 13.986] (13.829) |

#### latency / chain_4080_end

| method | O2: median [95% CI] (min) |
|---|---|
| calib_int64_mul_chain | 0.590 [0.590, 0.590] (0.588) |

#### paired ratios (baseline / candidate; > 1 means candidate faster)

| opt | comparison | setting | median ratio [95% CI] | CI excludes 1 |
|---|---|---|---|---|
| O2 | octahedral array apply int32 vs float matrix | L1_2K | 1.623 [1.619, 1.624] | yes |
| O2 | octahedral array apply int32 vs double matrix | L1_2K | 3.212 [3.204, 3.213] | yes |
| O2 | octahedral array apply float vs float matrix | L1_2K | 1.624 [1.617, 1.624] | yes |
| O2 | octahedral array apply float vs double matrix | L1_2K | 3.212 [3.200, 3.214] | yes |
| O2 | octahedral array apply double vs float matrix | L1_2K | 0.814 [0.813, 0.814] | yes |
| O2 | octahedral array apply double vs double matrix | L1_2K | 1.610 [1.609, 1.611] | yes |
| O2 | octahedral array apply int32 vs float matrix | 1M | 1.479 [1.467, 1.539] | yes |
| O2 | octahedral array apply int32 vs double matrix | 1M | 2.883 [2.736, 2.959] | yes |
| O2 | octahedral array apply float vs float matrix | 1M | 1.487 [1.424, 1.500] | yes |
| O2 | octahedral array apply float vs double matrix | 1M | 2.885 [2.633, 2.898] | yes |
| O2 | octahedral array apply double vs float matrix | 1M | 0.751 [0.741, 0.770] | yes |
| O2 | octahedral array apply double vs double matrix | 1M | 1.437 [1.375, 1.476] | yes |
| O2 | octahedral generic apply float vs float matrix | L1_2K | 0.813 [0.813, 0.813] | yes |
| O2 | octahedral generic apply float vs float matrix | 1M | 0.887 [0.872, 0.910] | yes |
| O2 | octahedral index compose vs double quaternion | L1_256 | 6.645 [6.633, 6.751] | yes |
| O2 | octahedral index compose vs double matrix | L1_256 | 10.279 [10.253, 10.442] | yes |
| O2 | octahedral index compose vs double quaternion | large_1M | 7.912 [7.245, 8.944] | yes |
| O2 | octahedral index compose vs double matrix | large_1M | 15.842 [14.412, 21.701] | yes |
| O2 | int64 qmul chain vs double quaternion chain | chain_4080 | 0.778 [0.777, 0.778] | yes |
| O2 | octahedral index chain vs double matrix chain | chain_4080 | 2.401 [2.397, 2.437] | yes |
| O2 | int64 apply vs double matrix apply | L1_2K | 0.713 [0.712, 0.715] | yes |
| O2 | int64 apply vs double matrix apply | 1M | 0.746 [0.717, 0.776] | yes |
| O2 | rational-matrix apply vs int-quaternion apply | L1_2K | 0.999 [0.995, 1.001] | no |
| O2 | Q1.30 fixed apply vs int-quaternion apply | L1_2K | 0.262 [0.261, 0.262] | yes |
| O2 | Q1.30 fixed apply vs float matrix | L1_2K | 0.094 [0.094, 0.094] | yes |
| O2 | Q1.30 fixed apply vs double matrix | L1_2K | 0.186 [0.186, 0.186] | yes |
| O2 | rational-matrix apply vs int-quaternion apply | 1M | 1.084 [1.013, 1.112] | yes |
| O2 | Q1.30 fixed apply vs int-quaternion apply | 1M | 0.314 [0.303, 0.334] | yes |
| O2 | Q1.30 fixed apply vs float matrix | 1M | 0.123 [0.121, 0.126] | yes |
| O2 | Q1.30 fixed apply vs double matrix | 1M | 0.238 [0.225, 0.247] | yes |
| O2 | rational-matrix compose vs int64 qmul | L1_256 | 0.649 [0.645, 0.650] | yes |
| O2 | rational-matrix compose (checked) vs int64 qmul (checked) | L1_256 | 0.467 [0.461, 0.467] | yes |
| O2 | rational-matrix compose + gcd reduce vs int64 qmul | L1_256 | 0.041 [0.041, 0.042] | yes |
| O2 | rational-matrix compose vs double matrix | L1_256 | 0.756 [0.756, 0.759] | yes |
| O2 | Q1.30 fixed qmul vs int64 qmul | L1_256 | 0.868 [0.863, 0.870] | yes |
| O2 | Q1.30 fixed qmul vs double quaternion | L1_256 | 0.655 [0.651, 0.659] | yes |
| O2 | rational-matrix compose vs int64 qmul | large_1M | 0.569 [0.502, 0.628] | yes |
| O2 | rational-matrix compose (checked) vs int64 qmul (checked) | large_1M | 0.468 [0.454, 0.472] | yes |
| O2 | rational-matrix compose + gcd reduce vs int64 qmul | large_1M | 0.045 [0.042, 0.052] | yes |
| O2 | rational-matrix compose vs double matrix | large_1M | 0.866 [0.820, 0.955] | yes |
| O2 | Q1.30 fixed qmul vs int64 qmul | large_1M | 0.339 [0.320, 0.404] | yes |
| O2 | Q1.30 fixed qmul vs double quaternion | large_1M | 0.257 [0.238, 0.297] | yes |
| O2 | rational-matrix chain vs int64 qmul chain | chain_4080 | 0.478 [0.474, 0.479] | yes |
| O2 | rational-matrix chain (checked) vs int64 qmul chain (checked) | chain_4080 | 0.610 [0.607, 0.615] | yes |
| O2 | Q1.30 fixed chain vs int64 qmul chain | chain_4080 | 0.284 [0.284, 0.287] | yes |
| O2 | Q1.30 fixed chain vs double quaternion chain | chain_4080 | 0.221 [0.221, 0.223] | yes |
