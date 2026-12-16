import FullCertificate
import Schedule

namespace Aloha.Certificate
noncomputable section

@[instance_reducible] def schedule : Schedule where
  row := witness
  zero := full.zero
  logs a := ⟨(full.bounded a).1.2,(full.bounded a).2.2⟩
  tests := full.tests

theorem exists_schedule : Nonempty Schedule := ⟨schedule⟩

#print axioms schedule
end
end Aloha.Certificate
