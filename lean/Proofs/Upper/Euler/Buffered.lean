import Proofs.Upper.Euler.Middle

namespace VASS.Ordinary

theorem buffered_circuit : BufferedCircuit := by
  intro d G p V S x P Q t g m N n hr hv hp hq hP hQ he ht hg hs hf hi hzt hzg hm hn
  obtain ⟨w,hw,hw'⟩ := Euler.fill hr hp hq ht hg hs hf hi hm N
  have hz := (hzt.copies m).append (hzg.copies N)
  have hl := hw'.length_eq
  simp only [List.length_append,copies_length] at hl
  have hn' : V*w.length ≤ n :=
    (Nat.mul_le_mul_left _ (by omega : w.length ≤ m*t.length + N*g.length)).trans hn
  have hperm := ((copies_append (P ++ w) Q n).trans
    ((copies_append P w n).append_right (copies Q n))).symm.trans (copies_perm hw' n)
  exact ⟨_,((hp.copies n).append (hw.copies n)).append (hq.copies n),
    Euler.three hv hw.subset hP hQ he (hz.perm hw'.symm) hn',
    (hz.copies n).perm hperm.symm,hperm⟩

end VASS.Ordinary
