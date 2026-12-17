import Proofs.Upper.Propagation.One
import Proofs.Upper.Visits.Pack

namespace VASS.Linear.Ordered.Visits

variable {X J T : Type} {d s c M : ℕ} {V : Visits X J T d s c}
    [Fintype X] {w : X → ℝ} {n : Fin s → Fin c → ℝ} {z : Fin (s+1) → Stock d} {R : ℝ}

omit [Fintype X] in
theorem eval_frame (k l : Fin s) (i : Fin d) (v : Stock d) :
    liftAt V.frame k v (.inr (.inr (.inr (l,i)))) = if l = k then v i else 0 := by
  simp only [liftAt,frame]
  split
  · exact eval_unit _ _
  · exact eval_empty _

theorem single_effect (hv : V.Valid M) (k : Fin s) (v : Stock d) (hmem : v ∈ V.space)
    (he : ∀ j, evaluate (V.L j) w = 0)
    (ha : z 0 = project V.left w) (hb : z (Fin.last s) = project V.right w)
    (hk : defect z (V.gain n) k = v) (hd : ∀ l, l ≠ k → defect z (V.gain n) l = 0) :
    ∀ j, evaluate (V.equations j) (pack w n z) = liftAt V.frame k v j := by
  rintro (j | i | i | ⟨l,i⟩)
  · rw [outer,he];exact (hv.kills j v hmem).symm
  · rw [start,ha,sub_self];exact (eval_empty _).symm
  · rw [finish,hb,sub_self];exact (eval_empty _).symm
  · rw [balance,eval_frame]
    by_cases h : l = k
    · subst l;rw [hk,if_pos rfl]
    · rw [hd l h,if_neg h,Pi.zero_apply]

theorem exception (hv : V.Valid M) (hi : V.Initialized) (k : Fin s) :
    ∃ v ∈ V.space, ∃ x, Positive V.outputs x ∧
      ∀ j, evaluate (V.equations j) x = liftAt V.frame k v j := by
  obtain ⟨u,hu,ha,hb,hm⟩ := hi
  let b : Fin s → Fin c → ℝ := fun _ _ => 1
  obtain ⟨t,y,ht,h₀,h₁,hy,hv',hd⟩ :=
    one_defect V.space V.active _ _ (V.gain b) k hv.support ha hb hm (gain_mem hv b)
  have hpos : Positive V.O (t • u) := by
    constructor
    · exact fun i => mul_nonneg ht.le (hu.1 i)
    · intro j
      rw [eval_scale]
      exact mul_pos ht (hu.2.2 j)
  refine ⟨_,hv',pack (t • u) b y,pack_positive hpos (fun _ _ => zero_lt_one) hy,
    single_effect hv k _ hv' ?_ ?_ ?_ rfl hd⟩
  · intro j;rw [eval_scale,hu.2.1,mul_zero]
  · rw [h₀];funext i;simp [project,eval_scale]
  · rw [h₁];funext i;simp [project,eval_scale]

end VASS.Linear.Ordered.Visits
