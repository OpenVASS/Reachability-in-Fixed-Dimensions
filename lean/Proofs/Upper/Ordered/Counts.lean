import Statements.PriceVisit
import Proofs.Upper.Graph.Prices

/-! The original walk supplies the real count vector used in the
approximate system. Erasing simple cycles leaves a bounded path. -/

namespace VASS.Ordinary

variable {d c D : ℕ} {G : List (Arc d)} {A : Fin c → Fin d → ℤ}

theorem CoversCycles.counts (h : CoversCycles G A D) (hd : 0 < D)
    (cs : List (List (Arc d))) (hc : ∀ u ∈ cs, SimpleCycle G u) :
    ∃ n : Fin c → ℕ, ∀ i,
      ∑ a, ((n a : ℝ)/D) * (A a i : ℝ) = (effect cs.flatten i : ℝ) := by
  have hd' : (D : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  induction cs with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | cons u cs ih =>
    obtain ⟨n,hn⟩ := ih fun a ha => hc _ (List.mem_cons_of_mem _ ha)
    obtain ⟨a,ha⟩ := h u (hc _ List.mem_cons_self)
    refine ⟨fun b => n b + (if b = a then 1 else 0),fun i => ?_⟩
    simp only [Nat.cast_add,add_div,add_mul,Finset.sum_add_distrib,hn,List.flatten_cons,
      effect_append,Int.cast_add]
    rw [add_comm]
    apply congrArg (· + (effect cs.flatten i : ℝ))
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl,Nat.cast_one,ha,Int.cast_mul,Int.cast_natCast,← mul_assoc,one_div,
        inv_mul_cancel₀ hd',one_mul]
    · intro b _ hb
      simp [hb]
    · simp

theorem old_counts : OldCounts := by
  intro d c G w p q A D h hd he
  obtain ⟨r,cs,hr,hn,hc,hp⟩ := cycle_erasure G w p q h
  obtain ⟨n,he⟩ := he.counts hd cs hc
  exact ⟨n,r,cs,hp,hr.subset,hr.length_le hn.of_append_left,hc,he⟩

end VASS.Ordinary
