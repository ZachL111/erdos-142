import Gains

namespace ConditionalColumns.Corners

set_option maxHeartbeats 4000000

theorem label_8 : tests labels[7] 7 = true := by decide +kernel
theorem label_9 : tests labels[8] 8 = true := by decide +kernel
theorem label_10 : tests labels[9] 9 = true := by decide +kernel
theorem label_11 : tests labels[10] 10 = true := by decide +kernel
theorem label_12 : tests labels[11] 11 = true := by decide +kernel
theorem label_13 : tests labels[12] 12 = true := by decide +kernel
theorem label_14 : tests labels[13] 13 = true := by decide +kernel

#print axioms label_8
#print axioms label_9
#print axioms label_10
#print axioms label_11
#print axioms label_12
#print axioms label_13
#print axioms label_14
end ConditionalColumns.Corners
