import Inputs

namespace Sampling

set_option maxHeartbeats 12000000

theorem column_1 : col1.Pass 0 1 100001 := by
  refine Column.assemble col1 ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms column_1

theorem column_2 : col2.Pass 1 4 99905 := by
  refine Column.assemble col2 ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms column_2

theorem column_3 : col3.Pass 4 9 99605 := by
  refine Column.assemble col3 ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms column_3

theorem column_4 : col4.Pass 9 17 99105 := by
  refine Column.assemble col4 ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms column_4

theorem column_5 : col5.Pass 17 30 98305 := by
  refine Column.assemble col5 ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms column_5

theorem column_6 : col6.Pass 30 46 97005 := by
  refine Column.assemble col6 ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms column_6

end Sampling
