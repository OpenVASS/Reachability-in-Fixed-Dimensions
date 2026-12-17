import Proofs.Transducer.Tapes

namespace VASS.Printer

open Function

variable {f : Table} {m r : ℕ}

theorem Steps.simulate {t i j x y u v w} (h : Steps f t i j x y u v w)
    (hf : Fits f m r) (a : Word) :
    ∃ n ≤ t, (machine f m r).next^[n] (inst m r i x u a) = inst m r j y v (a++w) := by
  induction h generalizing a with
  | one he => exact ⟨1,le_rfl,hf.one he a⟩
  | more _ e ih =>
    obtain ⟨n,hn,g⟩ := ih a
    exact ⟨n,hn.trans e,g⟩
  | seq _ _ ih ig =>
    obtain ⟨n,hn,g⟩ := ih a
    obtain ⟨s,hs,e⟩ := ig _
    exact ⟨s+n,by omega,by rw [iterate_add_apply,g,← List.append_assoc];exact e⟩

theorem Fits.prints (hf : Fits f m r) {t T x u w}
    (h : Steps f t 0 m (fun _ => 0) x u [] w) (ht : t+1 ≤ T) :
    (machine f m r).prints u w T := by
  obtain ⟨n,hn,he⟩ := h.simulate hf []
  rw [List.nil_append] at he
  have he₁ : (machine f m r).action (inst m r m x [] w) = none := by
    rw [hf.action,hf.terminal _ le_rfl];rfl
  have he₂ : (machine f m r).next (inst m r m x [] w) = inst m r m x [] w := by
    rw [Transducer.next,he₁]
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ T by omega)
  rw [hs,Nat.add_comm (n+1) s,Transducer.prints]
  simp only [iterate_add_apply,iterate_succ_apply,initial,he,iterate_fixed he₂]
  exact ⟨he₁,rfl⟩

/-- The number of states, work tapes and the transition table are
chosen once for the code, before quantifying over the input words. -/
theorem realize_program (p : Code) :
    ∃ (q r : ℕ) (M : Transducer q r), ∀ {u w t T}, Run p t [] [] u [] w →
      t+1 ≤ T → M.prints u w T := by
  obtain ⟨f,hf,he⟩ := link p
  obtain ⟨r,hr⟩ := register_bound f p.size
  have hfit : Fits f p.size r := ⟨he,hr⟩
  have hd : Valid [] 0 (fun _ => 0) := ⟨.nil,by simp,fun _ _ => rfl⟩
  exact ⟨_,r,machine f p.size r,fun h ht => hfit.prints (h.steps hd rfl hf) ht⟩

end VASS.Printer
