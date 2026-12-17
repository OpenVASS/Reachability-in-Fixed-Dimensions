import Proofs.Upper.MiddleList.Columns

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

variable {d L B M U X : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F Z W : Journey d} {H K : Space d} {J : Finset (Fin d)} {i : Fin d}
  {s t : Chain d}


variable {l r P D : ℕ} {A : Middle d} {T : Track d l} {C : Spine d l r}
  {js : List (Journey d)} {bs : List (Arc d)}

open Travel

variable {I : Type} {R : I → Site d} {E s₀ h a Y : ℕ} {V W₀ : Finset (Fin d)}
  {u₀ v₀ : List (Slice d)} {c : ℕ → Row d}

namespace Track


variable {h₀ : ℕ} {P₀ Q₀ : Finset (Fin d)}

theorem Realizes.exit (ht : T.Realizes G x w y H P) (he : BoundUpdates G E)
    (k : Fin l) (j : Fin d) :
    |((T.visit k).finish.stock j : ℝ) - T.history.z k.succ j| ≤ E := by
  have hr := ht.cross k
  have hb := (effect_bound hr.subset j E (fun _ ha => he _ ha j)).trans
    ((Nat.mul_le_mul_right _ (ht.short k)).trans (one_mul _).le)
  have hn : |effect (T.bridge k) j| ≤ (E : ℤ) := by
    rw [← Int.natCast_natAbs];exact_mod_cast hb
  have hs : ((T.point k.succ).stock j : ℝ) =
      (T.visit k).finish.stock j + (effect (T.bridge k) j : ℝ) := by exact_mod_cast hr.effect_eq j
  rw [abs_sub_comm,History.z,history]
  simp only [hs,add_sub_cancel_left]
  exact_mod_cast hn

theorem Chosen.original (h : T.Chosen F.graph J M D C)
    (ht : T.Realizes F.graph A.first A.middle A.last H P)
    (hp : P ≤ s₀) (he : BoundUpdates F.graph E)
    (hu : SideFit F.graph J V R F.start A.before A.first s₀ h₀ a D E u₀)
    (hv : SideFit (back F.graph) J W₀ R F.finish (back A.rest) A.last s₀ h₀ a D E v₀) :
    (Panel.mk F C J c D (.scanned V W₀ u₀ v₀)).Original T.history s₀ E := by
  have hl := hp.trans (show s₀ ≤ 2^s₀ from Nat.lt_two_pow_self.le)
  refine ⟨ht.pos,⟨hu.design,hv.design⟩,?_,?_,?_⟩
  · intro i
    simpa only [Panel.expected,Panel.stock,Panel.left,Sides.movement,History.z,history,
      Bool.false_eq_true,if_false,ht.first] using hu.close i
  · intro i
    rw [abs_sub_comm]
    simpa only [Panel.expected,Panel.stock,Panel.right,Sides.movement,History.z,history,
      if_true,ht.last] using hv.close i
  · intro k
    refine ⟨ht.run k,h.cover k,(ht.length k).trans hl,
      fun _ ha j => (ht.updates k _ ha j).trans hl,?_,ht.exit he k⟩
    intro j
    simp [History.z,history,ht.start]

theorem Chosen.recorded (h : T.Chosen F.graph J M D C)
    (ht : T.Realizes F.graph A.first A.middle A.last H P)
    (ha : A.Cut F P₀ Q₀ X Y U)
    (hu : SideFit F.graph J V R F.start A.before A.first s₀ h₀ a D E u₀)
    (hv : SideFit (back F.graph) J W₀ R F.finish (back A.rest) A.last s₀ h₀ a D E v₀) :
    C.Recorded D F.start.stock F.finish.stock (Slice.reference u₀) (Slice.reference v₀) := by
  intro i
  have h₁ := (ha.before_run).effect_eq i
  have h₂ := ha.right.run.effect_eq i
  have had := dvd_sub (dvd_add (hu.residue i) (h.balance ht i)) (hv.residue i)
  convert had using 1
  omega

end Track
end VASS.Ordinary.Raw.Terminal
