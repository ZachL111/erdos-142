import Gains

namespace ConditionalColumns.Corners

set_option maxHeartbeats 4000000

theorem label_1 : tests labels[0] 0 = true := by decide +kernel
theorem label_2 : tests labels[1] 1 = true := by decide +kernel
theorem label_3 : tests labels[2] 2 = true := by decide +kernel
theorem label_4 : tests labels[3] 3 = true := by decide +kernel
theorem label_5 : tests labels[4] 4 = true := by decide +kernel
theorem label_6 : tests labels[5] 5 = true := by decide +kernel
theorem label_7 : tests labels[6] 6 = true := by decide +kernel

#print axioms label_1
#print axioms label_2
#print axioms label_3
#print axioms label_4
#print axioms label_5
#print axioms label_6
#print axioms label_7
end ConditionalColumns.Corners
