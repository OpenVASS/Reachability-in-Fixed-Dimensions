import Statements.SignedEliminate
import Proofs.Upper.Eliminate.Restore

/-! The lifted updates recover the missing counter as an integer.
At each transition the signed reading forces that integer to be
nonnegative. No division or residue guard is required. -/

namespace VASS.Ordinary.Eliminate

open Store

variable {d B : ℕ} {i : Fin (d+1)} {G : List (Arc (d+1))}
variable {f : Row (d+1)}

private theorem read_split (s : Fin (d+1) → ℕ) :
    Linear.read f s =
      f i * (s i : ℤ) + ∑ j : Fin d, f (i.succAbove j) * (s (i.succAbove j) : ℤ) :=
  Fin.sum_univ_succAbove _ i

private theorem pairing_split (e : Row (d+1)) :
    pairing f e = f i * e i + ∑ j : Fin d, f (i.succAbove j) * e (i.succAbove j) :=
  Fin.sum_univ_succAbove _ i

private theorem signed_restore_step {a : Arc (d+1)} {x : Config (d+1)} {y : Config d}
    (hp : DropPrice f i) (hx : Valid f B x) (ha : a ∈ product G f B)
    (he : legal B a = true) (hf : (dropArc i a).Fires (dropConfig i x) y) :
    ∃ z, a.Fires x z ∧ dropConfig i z = y := by
  let e : ℤ := (x.stock i : ℤ) + a.change i
  have hxy (j : Fin d) : (y.stock j : ℤ) = (x.stock (i.succAbove j) : ℤ) +
      a.change (i.succAbove j) := hf.2.2 j
  have hsum : (∑ j : Fin d, f (i.succAbove j) * (y.stock j : ℤ)) =
      (∑ j : Fin d, f (i.succAbove j) * (x.stock (i.succAbove j) : ℤ)) +
      (∑ j : Fin d, f (i.succAbove j) * a.change (i.succAbove j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hxy j, mul_add]
  have hv : value B a.dst =
      f i * e + ∑ j : Fin d, f (i.succAbove j) * (y.stock j : ℤ) := by
    rw [(edge_facts ha).2, ← (show x.pc = a.src from hf.1), hx,
      read_split (i := i), pairing_split (i := i), hsum, show e = _ from rfl, mul_add]
    ac_rfl
  have htail : (∑ j : Fin d, f (i.succAbove j) * (y.stock j : ℤ)) ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg
      (hp.2 _ (Fin.succAbove_ne i j)) (Int.natCast_nonneg _)
  have hmul : 0 ≤ f i * e := by
    have hsign : 0 ≤ value B a.dst := (of_decide_eq_true he).2
    omega
  have hnonneg : 0 ≤ e := nonneg_of_mul_nonneg_right hmul hp.1
  let z : Config (d+1) :=
    ⟨y.pc, Fin.insertNth (α := fun _ => ℕ) i e.toNat y.stock⟩
  refine ⟨z, ⟨hf.1, hf.2.1, fun j => ?_⟩, Config.eq rfl fun j => ?_⟩
  · by_cases hj : j = i
    · subst j
      simp only [z, Fin.insertNth_apply_same, Int.toNat_of_nonneg hnonneg, e]
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      simpa only [z, Fin.insertNth_apply_succAbove] using hxy k
  · simp only [z, dropConfig, Fin.insertNth_apply_succAbove]

private theorem signed_restore_run {p y : Config d} {w : List (Arc d)}
    (h : Run (((product G f B).filter (legal B)).map (dropArc i)) p w y)
    (hp : DropPrice f i) :
    ∀ x, Valid f B x → dropConfig i x = p →
      ∃ z u, Run (product G f B) x u z ∧ dropConfig i z = y ∧
        Valid f B z ∧ u.length = w.length := by
  induction h with
  | nil =>
    intro x hx hdrop
    exact ⟨x, [], .nil _, hdrop, hx, rfl⟩
  | cons ha hf _ ih =>
    intro x hx hdrop
    obtain ⟨a, hm, rfl⟩ := List.mem_map.mp ha
    obtain ⟨ha, he⟩ := List.mem_filter.mp hm
    rw [← hdrop] at hf
    obtain ⟨z, hz, hd⟩ := signed_restore_step hp hx ha he hf
    obtain ⟨t, u, hu, ht, hv, hl⟩ := ih z (hx.step ha hz) hd
    exact ⟨t, a::u, .cons ha hz hu, ht, hv, congrArg Nat.succ hl⟩

private theorem eq_of_drop {x y : Config (d+1)} (hfi : 0 < f i)
    (hx : Valid f B x) (hy : Valid f B y) (h : dropConfig i x = dropConfig i y) :
    x = y := by
  have hpc : x.pc = y.pc := congrArg (fun z : Config d => z.pc) h
  have hstock (j : Fin d) : x.stock (i.succAbove j) = y.stock (i.succAbove j) :=
    congrArg (fun z : Config d => z.stock j) h
  have he : Linear.read f x.stock = Linear.read f y.stock := by rw [← hx, ← hy, hpc]
  rw [read_split (i := i), read_split (i := i),
    Finset.sum_congr rfl (fun j _ => by rw [hstock j])] at he
  refine Config.eq hpc fun j => ?_
  by_cases hj : j = i
  · subst j
    exact_mod_cast mul_left_cancel₀ (ne_of_gt hfi) (add_right_cancel he)
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    exact hstock k

theorem signed_sound {A : Instance (d+1)}
    (hp : DropPrice f i) (hx : (Linear.read f A.source.stock).natAbs ≤ B)
    (hy : (Linear.read f A.target.stock).natAbs ≤ B) (n : ℕ) :
    Short (signedRemove i f B A) n → Short A n := by
  rintro ⟨w, hw, hl⟩
  obtain ⟨z, u, hu, hz, hv, hlen⟩ := signed_restore_run hw hp
    (liftConfig f B A.source) (value_pack _ hx) rfl
  have hzt : z = liftConfig f B A.target := eq_of_drop hp.1 hv (value_pack _ hy) hz
  rw [hzt] at hu
  obtain ⟨_, hr, _⟩ := backward hu (value_pack _ hx)
  rw [forget_lift hx, forget_lift hy] at hr
  exact ⟨_, hr, by simpa [hlen] using hl⟩

theorem SignedBox.inBox {x : Config (d+1)} {w : List (Arc (d+1))}
    (h : SignedBox G f B x w) : InBox G f B x w :=
  fun u v y e g => (h u v y e g).2

theorem SignedBox.endpoints {x y : Config (d+1)} {w : List (Arc (d+1))}
    (h : SignedBox G f B x w) (hw : Run G x w y) :
    (Linear.read f x.stock).natAbs ≤ B ∧ (Linear.read f y.stock).natAbs ≤ B :=
  ⟨h.inBox.start, (h w [] y (List.append_nil _).symm hw).2⟩

private theorem signed_forward {x y : Config (d+1)} {w : List (Arc (d+1))}
    (h : Run G x w y) (hb : SignedBox G f B x w) :
    ∃ u, Run ((product G f B).filter (legal B)) (liftConfig f B x) u (liftConfig f B y) ∧
      u.map (project B) = w := by
  induction h with
  | nil => exact ⟨[], .nil _, rfl⟩
  | @cons x y z a w ha hf _ ih =>
    have hstart := hb [] _ x rfl (.nil _)
    have htail : SignedBox G f B y w :=
      fun u v t e g => hb (a::u) v t (congrArg (List.cons a) e) (.cons ha hf g)
    have hnext := htail [] _ y rfl (.nil _)
    obtain ⟨u, hu, rfl⟩ := ih htail
    have he := hnext.2
    rw [hf.reading] at he
    have hm := lift_mem ha hstart.2 he
    have hlegal : legal B (liftArc f B a (Linear.read f x.stock)) = true := by
      unfold legal liftArc
      rw [value_pack _ hstart.2, value_pack _ he, ← hf.reading]
      exact decide_eq_true ⟨hstart.1, hnext.1⟩
    refine ⟨_, .cons (List.mem_filter.mpr ⟨hm,hlegal⟩) ?_ hu, ?_⟩
    · unfold liftConfig liftArc Arc.Fires
      simp only [hf.1, hf.2.1, hf.reading]
      exact ⟨trivial, trivial, hf.2.2⟩
    · rw [List.map_cons, project_lift hstart.2 he]

theorem signed_complete {A : Instance (d+1)} {w : List (Arc (d+1))}
    (h : Run A.graph A.source w A.target) (hb : SignedBox A.graph f B A.source w) :
    Short (signedRemove i f B A) w.length := by
  obtain ⟨u, hu, rfl⟩ := signed_forward h hb
  refine ⟨u.map (dropArc i), hu.map (dropConfig i) (dropArc i) ?_ ?_, by simp⟩
  · exact fun a ha => List.mem_map.mpr ⟨a, ha, rfl⟩
  · exact fun _ _ _ _ hf => ⟨hf.1, hf.2.1, fun j => hf.2.2 (i.succAbove j)⟩

end VASS.Ordinary.Eliminate
