import Proofs.Upper.ScanForm.Integer

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

namespace Scan

variable {k : Segment d} {s : List (Segment d)} {b : Row d}

variable {B : Sheet d} {r : ℕ} {m : k.Y → ℕ} {y : B.Y → ℕ} {a : Row d}

variable {X : Type} [Fintype X] {f : X → ℕ}

omit [Fintype X] in
theorem tickets (hk : k.Valid G J V H K W S Q T D) {e : k.Y → X}
    (he : Function.Injective e) :
    k.part.Ticketed G f H S Q T D (k.atCount (f ∘ e) r).moves := by
  intro j hj
  obtain ⟨Y,n,P,x,M,u,h₁,h₂,h₃,hu,ht,hm,hc⟩ := hk.tickets (f ∘ e) j hj
  exact ⟨Y,n,P,x,M,e ∘ u,h₁,h₂,h₃,he.comp hu,ht,hm,hc⟩

theorem tested {t : List (Stage d)}
    (hb : read B.bill y = Stage.bill t)
    (ht : ∀ z, 1 ≤ (push B k C J).valI z a (pack B k r m y)) :
    (k.atCount m r).Tests J C a t := by
  intro i hi b c hbc
  have hh : k.part.stops = b ++ c := hbc
  have hn : b.length < k.part.stops.length+1 := by rw [hh,List.length_append];omega
  have h := ht (.inl (⟨i,hi⟩,⟨b.length,hn⟩))
  rw [head_read,hb] at h
  have he : k.part.stops.take b.length = b := by rw [hh,List.take_left]
  change 1 ≤ a i + read (k.stepSum (k.part.stops.take b.length) i) m -
    (C : ℤ)*((r : ℤ) + Stage.bill t) at h
  rw [he,mov (r := r)] at h
  rw [show Stage.bill (k.atCount m r :: t) = r + Stage.bill t by simp [Stage.bill,Segment.atCount],
    Nat.cast_mul,Nat.cast_add]
  exact le_sub_iff_add_le.mp h

omit [Fintype X] in
theorem lift_inj (e : (Option k.Y ⊕ B.Y) → X) (he : Function.Injective e) :
    Function.Injective (fun j => e (.inl (some j))) ∧ Function.Injective (e ∘ Sum.inr) :=
  ⟨he.comp (Sum.inl_injective.comp (Option.some_injective _)),he.comp Sum.inr_injective⟩

theorem extract (h : Scan G J V K W S Q T D p q U b s) (hf : (∑ i, f i) ≤ S)
    {x : Row d} (hx : ∀ i ∈ U, b i ≤ x i) (e : (form C J s).Y → X) (he : Function.Injective e)
    (ht : ∀ t, 1 ≤ (form C J s).valI t a (f ∘ e)) :
    ∃ t, Scanned G J f S Q T W C D p q U x a t ∧ t.length = s.length ∧
      Stage.original t = Segment.reference s ∧ read (form C J s).bill (f ∘ e) = Stage.bill t ∧
      ∀ i, read ((form C J s).move i) (f ∘ e) = Stage.total t i := by
  induction h generalizing x a with
  | nil =>
    refine ⟨[],.nil,rfl,rfl,?_,?_⟩
    · simp [form,blank,Linear.read,Stage.bill]
    · simp [form,blank,Linear.read,Stage.total]
  | @cons k s q b H hk hu _ ih =>
    let B := form C J s
    let r := f (e (.inl none))
    let g : k.Y → X := fun j => e (.inl (some j))
    let v : B.Y → X := e ∘ Sum.inr
    obtain ⟨hg,hv⟩ := lift_inj (B := B) (k := k) e he
    have eq : f ∘ e = pack B k r (f ∘ g) (f ∘ v) := by
      funext j
      rcases j with (_|i)|i <;> rfl
    rw [eq] at ht ⊢
    change ∀ z, 1 ≤ (push B k C J).valI z a (pack B k r (f ∘ g) (f ∘ v)) at ht
    let u := k.atCount (f ∘ g) r
    have hl : ∀ z, 1 ≤ B.valI z (u.next C a) (f ∘ v) := by
      intro z
      have hh := ht (.inr z)
      rw [tail_read] at hh
      exact hh
    obtain ⟨t,hs,hℓ,ho,hb,hm⟩ := ih (x := k.part.target) (fun _ _ => le_rfl) v hv hl
    have hr : r ≤ S := (single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (mem_univ (e (.inl none)))).trans hf
    refine ⟨u::t,.cons (k := u) hk.select hr hk.records (tickets (e := g) (r := r) hk hg) hk.active
      (fun i hi => (hu i hi).trans (hx i hi)) (tested (B := B) (r := r) (m := f ∘ g) hb ht) hs,?_,?_,?_,?_⟩
    · simp [hℓ]
    · funext i
      exact congrArg (u.reference i + ·) (congrFun ho i)
    · change read (push B k C J).bill (pack B k r (f ∘ g) (f ∘ v)) = _
      rw [bill_read,hb]
      simp [Stage.bill,u,Segment.atCount]
    · intro i
      change read ((push B k C J).move i) (pack B k r (f ∘ g) (f ∘ v)) = _
      rw [shift_read,hm]
      rfl

end Scan
end
end VASS.Ordinary.Raw.Terminal
