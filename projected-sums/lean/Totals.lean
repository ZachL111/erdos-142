import Inputs

namespace Projected

set_option maxHeartbeats 12000000

theorem column_1 : col1.Pass 0 1 100001 := by
  refine Column.assemble col1 ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms column_1

theorem column_2 : col2.Pass 1 2 99905 := by
  refine Column.assemble col2 ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms column_2

theorem column_3 : col3.Pass 2 4 99805 := by
  refine Column.assemble col3 ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms column_3

theorem column_4 : col4.Pass 4 8 99605 := by
  refine Column.assemble col4 ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms column_4

theorem column_5 : col5.Pass 8 14 99205 := by
  refine Column.assemble col5 ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms column_5

theorem column_6 : col6.Pass 14 20 98605 := by
  refine Column.assemble col6 ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms column_6

theorem column_7 : col7.Pass 20 27 98005 := by
  refine Column.assemble col7 ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms column_7

theorem column_8 : col8.Pass 27 34 97305 := by
  refine Column.assemble col8 ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms column_8

end Projected
