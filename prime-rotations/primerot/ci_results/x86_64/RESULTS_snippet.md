## ubuntu-24.04 (preliminary: shared CI VM, noisy)
Linux-7.0.0-1020-azure-x86_64-with-glibc2.39 | x86_64 | CPU: AMD EPYC 7763 64-Core Processor | cores: 4
compiler: clang: Ubuntu clang version 18.1.3 (1ubuntu1)
[before] 09:20:12 up 6 min,  0 user,  load average: 0.44, 0.16, 0.05
    PID %CPU     ELAPSED COMMAND
       2264 16.8       00:15 Runner.Worker
       2246  6.3       00:16 Runner.Listener
       2449  1.0       00:02 python3
          1  0.6       06:57 systemd
       2120  0.2       06:43 provjobd2702910
       1558  0.2       06:46 python3
         15  0.2       06:57 pr/ttyS0
         60  0.1       06:57 kworker/1:1-mm_percpu_wq
[after] 09:21:22 up 8 min,  0 user,  load average: 0.85, 0.36, 0.13
    PID %CPU     ELAPSED COMMAND
       2264  3.3       01:26 Runner.Worker
       2246  1.3       01:27 Runner.Listener
          1  0.5       08:08 systemd
       2120  0.4       07:54 provjobd2702910
       1558  0.1       07:57 python3
         15  0.1       08:08 pr/ttyS0
         60  0.1       08:08 kworker/1:1-events
        164  0.1       08:07 systemd-journal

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

Machine: Linux-7.0.0-1020-azure-x86_64-with-glibc2.39 | x86_64 | CPU: AMD EPYC 7763 64-Core Processor | cores: 4

Clock calibration (O2): 0.932 ns per dependent 64-bit multiply -> ~3.22 GHz effective (assuming 3-cycle MUL latency)


#### apply / 1M

| method | O2: median [95% CI] (min) |
|---|---|
| a_float_matrix | 0.978 [0.971, 0.985] (0.958) |
| a_double_matrix | 1.688 [1.645, 1.714] (1.589) |
| b_double_quat_sandwich_literal | 2.840 [2.824, 2.873] (2.801) |
| b_double_quat_rotate_fast | 2.233 [2.218, 2.246] (2.198) |
| c_double_quat_to_matrix_then_apply | 1.645 [1.622, 1.687] (1.578) |
| d_cube_generic_float | 1.034 [1.025, 1.036] (1.012) |
| d_cube_generic_double | 1.734 [1.714, 1.756] (1.648) |
| e_cube_generic_int32 | 1.154 [1.147, 1.163] (1.129) |
| d_cube_array_float | 0.661 [0.643, 0.672] (0.610) |
| d_cube_array_double | 1.477 [1.439, 1.514] (1.376) |
| e_cube_array_int32 | 0.913 [0.898, 0.937] (0.884) |
| f_intquat_int64 | 2.998 [2.978, 3.005] (2.949) |
| f_intquat_int64_div_N_to_double | 4.351 [4.335, 4.365] (4.311) |
| f_intquat_int64_checked | 3.346 [3.329, 3.361] (3.281) |
| g_ratmat_int64 | 3.010 [2.992, 3.020] (2.974) |
| h_fixedq130_matrix_int32 | 14.999 [14.989, 15.024] (14.955) |

#### apply / L1_2K

| method | O2: median [95% CI] (min) |
|---|---|
| a_float_matrix | 0.910 [0.910, 0.924] (0.904) |
| a_double_matrix | 1.128 [1.118, 1.142] (1.117) |
| b_double_quat_sandwich_literal | 2.635 [2.630, 2.659] (2.621) |
| b_double_quat_rotate_fast | 1.996 [1.993, 2.033] (1.992) |
| c_double_quat_to_matrix_then_apply | 1.126 [1.121, 1.145] (1.119) |
| d_cube_generic_float | 0.937 [0.934, 1.016] (0.928) |
| d_cube_generic_double | 1.060 [0.934, 1.254] (0.928) |
| e_cube_generic_int32 | 1.056 [1.047, 1.126] (1.046) |
| d_cube_array_float | 0.560 [0.559, 0.560] (0.553) |
| d_cube_array_double | 0.497 [0.485, 0.517] (0.483) |
| e_cube_array_int32 | 0.838 [0.838, 0.854] (0.831) |
| f_intquat_int64 | 2.802 [2.801, 2.807] (2.795) |
| f_intquat_int64_div_N_to_double | 4.205 [4.199, 4.206] (4.195) |
| f_intquat_int64_checked | 3.128 [3.126, 3.131] (3.118) |
| g_ratmat_int64 | 2.802 [2.801, 2.806] (2.793) |
| h_fixedq130_matrix_int32 | 4.594 [4.590, 4.615] (4.580) |

#### compose / L1_256

| method | O2: median [95% CI] (min) |
|---|---|
| double_matrix | 5.334 [5.096, 5.589] (5.092) |
| double_quat | 2.349 [2.347, 2.441] (2.341) |
| cube_struct | 4.090 [4.089, 4.101] (4.072) |
| cube_index_table | 0.531 [0.530, 0.538] (0.522) |
| int64_qmul | 5.011 [5.009, 5.374] (5.002) |
| int64_qmul_checked | 13.741 [13.736, 14.375] (13.727) |
| ratmat | 9.889 [9.573, 11.160] (9.564) |
| ratmat_checked | 11.801 [11.699, 13.179] (11.675) |
| ratmat_gcd_reduced | 127.820 [125.410, 128.930] (125.059) |
| fixedq130_qmul | 7.977 [7.959, 8.235] (7.952) |

#### compose / large_1M

| method | O2: median [95% CI] (min) |
|---|---|
| double_matrix | 7.611 [7.353, 7.892] (7.001) |
| double_quat | 3.737 [3.669, 3.918] (3.583) |
| cube_struct | 4.605 [4.576, 4.616] (4.564) |
| cube_index_table | 0.556 [0.546, 0.721] (0.537) |
| int64_qmul | 5.870 [5.827, 6.041] (5.761) |
| int64_qmul_checked | 13.989 [13.826, 14.269] (13.768) |
| ratmat | 10.796 [10.712, 10.902] (10.601) |
| ratmat_checked | 13.311 [13.195, 13.595] (13.066) |
| ratmat_gcd_reduced | 149.056 [149.015, 149.183] (148.869) |
| fixedq130_qmul | 25.173 [24.925, 25.537] (24.910) |

#### latency / chain_4080

| method | O2: median [95% CI] (min) |
|---|---|
| calib_int64_mul_chain | 0.932 [0.931, 0.932] (0.925) |
| double_matrix | 5.683 [5.671, 5.738] (5.664) |
| double_quat | 6.133 [6.119, 6.136] (6.115) |
| cube_struct | 6.989 [6.984, 6.990] (6.980) |
| cube_index_table | 1.886 [1.885, 1.887] (1.880) |
| int64_qmul | 5.033 [5.025, 5.040] (5.022) |
| int64_qmul_checked | 19.337 [19.334, 19.342] (19.313) |
| ratmat | 11.959 [11.956, 12.014] (11.921) |
| ratmat_checked | 15.709 [15.560, 15.746] (15.495) |
| ratmat_gcd_reduced | 77.805 [77.397, 78.885] (77.321) |
| fixedq130_qmul | 21.720 [20.774, 21.754] (20.741) |

#### latency / chain_4080_end

| method | O2: median [95% CI] (min) |
|---|---|
| calib_int64_mul_chain | 0.931 [0.931, 0.932] (0.925) |

#### paired ratios (baseline / candidate; > 1 means candidate faster)

| opt | comparison | setting | median ratio [95% CI] | CI excludes 1 |
|---|---|---|---|---|
| O2 | octahedral array apply int32 vs float matrix | L1_2K | 1.086 [1.065, 1.103] | yes |
| O2 | octahedral array apply int32 vs double matrix | L1_2K | 1.338 [1.320, 1.363] | yes |
| O2 | octahedral array apply float vs float matrix | L1_2K | 1.626 [1.624, 1.651] | yes |
| O2 | octahedral array apply float vs double matrix | L1_2K | 2.014 [1.998, 2.041] | yes |
| O2 | octahedral array apply double vs float matrix | L1_2K | 1.830 [1.760, 1.877] | yes |
| O2 | octahedral array apply double vs double matrix | L1_2K | 2.268 [2.208, 2.307] | yes |
| O2 | octahedral array apply int32 vs float matrix | 1M | 1.074 [1.036, 1.083] | yes |
| O2 | octahedral array apply int32 vs double matrix | 1M | 1.846 [1.791, 1.854] | yes |
| O2 | octahedral array apply float vs float matrix | 1M | 1.489 [1.458, 1.521] | yes |
| O2 | octahedral array apply float vs double matrix | 1M | 2.577 [2.467, 2.625] | yes |
| O2 | octahedral array apply double vs float matrix | 1M | 0.666 [0.646, 0.682] | yes |
| O2 | octahedral array apply double vs double matrix | 1M | 1.152 [1.105, 1.176] | yes |
| O2 | octahedral generic apply float vs float matrix | L1_2K | 0.971 [0.896, 0.989] | yes |
| O2 | octahedral generic apply float vs float matrix | 1M | 0.946 [0.939, 0.960] | yes |
| O2 | octahedral index compose vs double quaternion | L1_256 | 4.424 [4.393, 4.539] | yes |
| O2 | octahedral index compose vs double matrix | L1_256 | 10.062 [9.552, 10.392] | yes |
| O2 | octahedral index compose vs double quaternion | large_1M | 6.723 [5.088, 7.044] | yes |
| O2 | octahedral index compose vs double matrix | large_1M | 13.680 [10.195, 14.026] | yes |
| O2 | int64 qmul chain vs double quaternion chain | chain_4080 | 1.218 [1.217, 1.219] | yes |
| O2 | octahedral index chain vs double matrix chain | chain_4080 | 3.012 [3.008, 3.042] | yes |
| O2 | int64 apply vs double matrix apply | L1_2K | 0.402 [0.399, 0.408] | yes |
| O2 | int64 apply vs double matrix apply | 1M | 0.564 [0.549, 0.570] | yes |
| O2 | rational-matrix apply vs int-quaternion apply | L1_2K | 1.000 [0.998, 1.001] | no |
| O2 | Q1.30 fixed apply vs int-quaternion apply | L1_2K | 0.610 [0.607, 0.611] | yes |
| O2 | Q1.30 fixed apply vs float matrix | L1_2K | 0.198 [0.197, 0.201] | yes |
| O2 | Q1.30 fixed apply vs double matrix | L1_2K | 0.244 [0.243, 0.249] | yes |
| O2 | rational-matrix apply vs int-quaternion apply | 1M | 0.995 [0.992, 1.003] | no |
| O2 | Q1.30 fixed apply vs int-quaternion apply | 1M | 0.200 [0.199, 0.200] | yes |
| O2 | Q1.30 fixed apply vs float matrix | 1M | 0.065 [0.065, 0.066] | yes |
| O2 | Q1.30 fixed apply vs double matrix | 1M | 0.113 [0.110, 0.114] | yes |
| O2 | rational-matrix compose vs int64 qmul | L1_256 | 0.507 [0.449, 0.523] | yes |
| O2 | rational-matrix compose (checked) vs int64 qmul (checked) | L1_256 | 1.164 [1.042, 1.176] | yes |
| O2 | rational-matrix compose + gcd reduce vs int64 qmul | L1_256 | 0.039 [0.039, 0.043] | yes |
| O2 | rational-matrix compose vs double matrix | L1_256 | 0.517 [0.478, 0.551] | yes |
| O2 | Q1.30 fixed qmul vs int64 qmul | L1_256 | 0.628 [0.625, 0.653] | yes |
| O2 | Q1.30 fixed qmul vs double quaternion | L1_256 | 0.295 [0.293, 0.296] | yes |
| O2 | rational-matrix compose vs int64 qmul | large_1M | 0.542 [0.540, 0.564] | yes |
| O2 | rational-matrix compose (checked) vs int64 qmul (checked) | large_1M | 1.051 [1.022, 1.081] | yes |
| O2 | rational-matrix compose + gcd reduce vs int64 qmul | large_1M | 0.039 [0.039, 0.041] | yes |
| O2 | rational-matrix compose vs double matrix | large_1M | 0.705 [0.683, 0.737] | yes |
| O2 | Q1.30 fixed qmul vs int64 qmul | large_1M | 0.233 [0.228, 0.242] | yes |
| O2 | Q1.30 fixed qmul vs double quaternion | large_1M | 0.148 [0.147, 0.153] | yes |
| O2 | rational-matrix chain vs int64 qmul chain | chain_4080 | 0.420 [0.420, 0.422] | yes |
| O2 | rational-matrix chain (checked) vs int64 qmul chain (checked) | chain_4080 | 1.231 [1.228, 1.243] | yes |
| O2 | Q1.30 fixed chain vs int64 qmul chain | chain_4080 | 0.232 [0.231, 0.243] | yes |
| O2 | Q1.30 fixed chain vs double quaternion chain | chain_4080 | 0.282 [0.282, 0.295] | yes |
