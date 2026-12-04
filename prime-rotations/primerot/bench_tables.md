Machine: macOS-26.5.1-arm64-arm-64bit-Mach-O | arm64 | CPU: Apple M3 | cores: 8

Clock calibration (O2): 0.743 ns per dependent 64-bit multiply -> ~4.04 GHz effective (assuming 3-cycle MUL latency)


#### apply / 1M

| method | O2: median [95% CI] (min) |
|---|---|
| a_float_matrix | 0.285 [0.283, 0.296] (0.280) |
| a_double_matrix | 0.581 [0.572, 0.587] (0.559) |
| b_double_quat_sandwich_literal | 1.099 [1.098, 1.106] (1.091) |
| b_double_quat_rotate_fast | 0.950 [0.948, 0.952] (0.943) |
| c_double_quat_to_matrix_then_apply | 0.576 [0.564, 0.584] (0.550) |
| d_cube_generic_float | 0.490 [0.478, 0.513] (0.453) |
| d_cube_generic_double | 0.812 [0.764, 0.828] (0.700) |
| e_cube_generic_int32 | 0.475 [0.473, 0.514] (0.455) |
| d_cube_array_float | 0.283 [0.282, 0.288] (0.278) |
| d_cube_array_double | 0.556 [0.553, 0.567] (0.529) |
| e_cube_array_int32 | 0.239 [0.237, 0.245] (0.233) |
| f_intquat_int64 | 1.564 [1.563, 1.565] (1.546) |
| f_intquat_int64_div_N_to_double | 1.682 [1.679, 1.684] (1.569) |
| f_intquat_int64_checked | 2.584 [2.540, 2.585] (2.405) |
| g_ratmat_int64 | 1.564 [1.561, 1.565] (1.546) |
| h_fixedq130_matrix_int32 | 2.123 [2.121, 2.124] (1.985) |

#### apply / L1_2K

| method | O2: median [95% CI] (min) |
|---|---|
| a_float_matrix | 0.279 [0.267, 0.286] (0.260) |
| a_double_matrix | 0.514 [0.513, 0.515] (0.512) |
| b_double_quat_sandwich_literal | 1.073 [1.070, 1.075] (1.063) |
| b_double_quat_rotate_fast | 0.920 [0.919, 0.921] (0.915) |
| c_double_quat_to_matrix_then_apply | 0.526 [0.519, 0.552] (0.514) |
| d_cube_generic_float | 0.404 [0.404, 0.404] (0.403) |
| d_cube_generic_double | 0.466 [0.465, 0.467] (0.457) |
| e_cube_generic_int32 | 0.406 [0.406, 0.407] (0.404) |
| d_cube_array_float | 0.270 [0.267, 0.283] (0.260) |
| d_cube_array_double | 0.380 [0.359, 0.397] (0.347) |
| e_cube_array_int32 | 0.257 [0.243, 0.274] (0.225) |
| f_intquat_int64 | 1.501 [1.499, 1.502] (1.484) |
| f_intquat_int64_div_N_to_double | 1.613 [1.612, 1.614] (1.492) |
| f_intquat_int64_checked | 2.747 [2.646, 2.757] (2.562) |
| g_ratmat_int64 | 1.500 [1.499, 1.502] (1.484) |
| h_fixedq130_matrix_int32 | 2.098 [2.096, 2.099] (2.079) |

#### compose / L1_256

| method | O2: median [95% CI] (min) |
|---|---|
| double_matrix | 2.219 [2.216, 2.221] (2.201) |
| double_quat | 1.395 [1.391, 1.396] (1.380) |
| cube_struct | 1.240 [1.232, 1.246] (1.210) |
| cube_index_table | 0.293 [0.293, 0.293] (0.292) |
| int64_qmul | 2.742 [2.741, 2.746] (2.737) |
| int64_qmul_checked | 5.261 [5.228, 5.272] (5.078) |
| ratmat | 4.528 [4.525, 4.554] (4.506) |
| ratmat_checked | 8.926 [8.921, 8.929] (8.653) |
| ratmat_gcd_reduced | 72.986 [72.233, 74.822] (70.587) |
| fixedq130_qmul | 3.668 [3.664, 3.671] (3.650) |

#### compose / large_1M

| method | O2: median [95% CI] (min) |
|---|---|
| double_matrix | 3.352 [3.343, 3.360] (3.304) |
| double_quat | 1.403 [1.401, 1.406] (1.382) |
| cube_struct | 1.296 [1.293, 1.302] (1.275) |
| cube_index_table | 0.293 [0.293, 0.294] (0.272) |
| int64_qmul | 2.748 [2.746, 2.758] (2.735) |
| int64_qmul_checked | 5.347 [5.344, 5.364] (5.242) |
| ratmat | 4.853 [4.787, 4.964] (4.632) |
| ratmat_checked | 9.277 [9.266, 9.321] (9.242) |
| ratmat_gcd_reduced | 96.073 [95.990, 96.112] (95.712) |
| fixedq130_qmul | 3.687 [3.675, 3.704] (3.650) |

#### latency / chain_4080

| method | O2: median [95% CI] (min) |
|---|---|
| calib_int64_mul_chain | 0.743 [0.740, 0.743] (0.739) |
| double_matrix | 3.298 [3.296, 3.302] (3.126) |
| double_quat | 3.997 [3.994, 3.999] (3.968) |
| cube_struct | 5.081 [5.078, 5.083] (5.071) |
| cube_index_table | 1.988 [1.988, 1.989] (1.972) |
| int64_qmul | 3.224 [3.223, 3.230] (3.211) |
| int64_qmul_checked | 8.398 [8.301, 8.525] (8.150) |
| ratmat | 4.979 [4.954, 5.171] (4.933) |
| ratmat_checked | 10.133 [10.066, 10.256] (9.940) |
| ratmat_gcd_reduced | 29.186 [28.879, 29.499] (28.078) |
| fixedq130_qmul | 5.028 [5.025, 5.029] (5.012) |

#### latency / chain_4080_end

| method | O2: median [95% CI] (min) |
|---|---|
| calib_int64_mul_chain | 0.742 [0.740, 0.743] (0.739) |

#### paired ratios (baseline / candidate; > 1 means candidate faster)

| opt | comparison | setting | median ratio [95% CI] | CI excludes 1 |
|---|---|---|---|---|
| O2 | octahedral array apply int32 vs float matrix | L1_2K | 1.084 [1.024, 1.117] | yes |
| O2 | octahedral array apply int32 vs double matrix | L1_2K | 1.998 [1.896, 2.117] | yes |
| O2 | octahedral array apply float vs float matrix | L1_2K | 1.011 [0.965, 1.068] | no |
| O2 | octahedral array apply float vs double matrix | L1_2K | 1.903 [1.815, 1.925] | yes |
| O2 | octahedral array apply double vs float matrix | L1_2K | 0.738 [0.710, 0.751] | yes |
| O2 | octahedral array apply double vs double matrix | L1_2K | 1.359 [1.293, 1.431] | yes |
| O2 | octahedral array apply int32 vs float matrix | 1M | 1.192 [1.162, 1.205] | yes |
| O2 | octahedral array apply int32 vs double matrix | 1M | 2.431 [2.380, 2.456] | yes |
| O2 | octahedral array apply float vs float matrix | 1M | 1.010 [0.998, 1.022] | no |
| O2 | octahedral array apply float vs double matrix | 1M | 2.051 [2.021, 2.061] | yes |
| O2 | octahedral array apply double vs float matrix | 1M | 0.511 [0.502, 0.536] | yes |
| O2 | octahedral array apply double vs double matrix | 1M | 1.032 [1.030, 1.047] | yes |
| O2 | octahedral generic apply float vs float matrix | L1_2K | 0.691 [0.660, 0.706] | yes |
| O2 | octahedral generic apply float vs float matrix | 1M | 0.593 [0.560, 0.614] | yes |
| O2 | octahedral index compose vs double quaternion | L1_256 | 4.757 [4.747, 4.772] | yes |
| O2 | octahedral index compose vs double matrix | L1_256 | 7.576 [7.558, 7.583] | yes |
| O2 | octahedral index compose vs double quaternion | large_1M | 4.787 [4.777, 4.795] | yes |
| O2 | octahedral index compose vs double matrix | large_1M | 11.446 [11.384, 11.507] | yes |
| O2 | int64 qmul chain vs double quaternion chain | chain_4080 | 1.239 [1.237, 1.240] | yes |
| O2 | octahedral index chain vs double matrix chain | chain_4080 | 1.659 [1.657, 1.660] | yes |
| O2 | int64 apply vs double matrix apply | L1_2K | 0.342 [0.342, 0.343] | yes |
| O2 | int64 apply vs double matrix apply | 1M | 0.372 [0.365, 0.376] | yes |
| O2 | rational-matrix apply vs int-quaternion apply | L1_2K | 1.000 [0.999, 1.001] | no |
| O2 | Q1.30 fixed apply vs int-quaternion apply | L1_2K | 0.715 [0.714, 0.716] | yes |
| O2 | Q1.30 fixed apply vs float matrix | L1_2K | 0.132 [0.127, 0.136] | yes |
| O2 | Q1.30 fixed apply vs double matrix | L1_2K | 0.245 [0.245, 0.245] | yes |
| O2 | rational-matrix apply vs int-quaternion apply | 1M | 1.001 [0.999, 1.002] | no |
| O2 | Q1.30 fixed apply vs int-quaternion apply | 1M | 0.737 [0.736, 0.738] | yes |
| O2 | Q1.30 fixed apply vs float matrix | 1M | 0.134 [0.133, 0.139] | yes |
| O2 | Q1.30 fixed apply vs double matrix | 1M | 0.274 [0.270, 0.277] | yes |
| O2 | rational-matrix compose vs int64 qmul | L1_256 | 0.606 [0.602, 0.606] | yes |
| O2 | rational-matrix compose (checked) vs int64 qmul (checked) | L1_256 | 0.589 [0.585, 0.591] | yes |
| O2 | rational-matrix compose + gcd reduce vs int64 qmul | L1_256 | 0.038 [0.037, 0.038] | yes |
| O2 | rational-matrix compose vs double matrix | L1_256 | 0.490 [0.487, 0.490] | yes |
| O2 | Q1.30 fixed qmul vs int64 qmul | L1_256 | 0.748 [0.747, 0.749] | yes |
| O2 | Q1.30 fixed qmul vs double quaternion | L1_256 | 0.380 [0.379, 0.381] | yes |
| O2 | rational-matrix compose vs int64 qmul | large_1M | 0.566 [0.554, 0.580] | yes |
| O2 | rational-matrix compose (checked) vs int64 qmul (checked) | large_1M | 0.576 [0.575, 0.577] | yes |
| O2 | rational-matrix compose + gcd reduce vs int64 qmul | large_1M | 0.029 [0.029, 0.029] | yes |
| O2 | rational-matrix compose vs double matrix | large_1M | 0.689 [0.678, 0.701] | yes |
| O2 | Q1.30 fixed qmul vs int64 qmul | large_1M | 0.747 [0.742, 0.749] | yes |
| O2 | Q1.30 fixed qmul vs double quaternion | large_1M | 0.380 [0.379, 0.381] | yes |
| O2 | rational-matrix chain vs int64 qmul chain | chain_4080 | 0.648 [0.624, 0.652] | yes |
| O2 | rational-matrix chain (checked) vs int64 qmul chain (checked) | chain_4080 | 0.829 [0.811, 0.837] | yes |
| O2 | Q1.30 fixed chain vs int64 qmul chain | chain_4080 | 0.642 [0.641, 0.642] | yes |
| O2 | Q1.30 fixed chain vs double quaternion chain | chain_4080 | 0.795 [0.794, 0.796] | yes |
