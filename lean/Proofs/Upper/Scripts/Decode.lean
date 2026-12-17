import Proofs.Upper.Scripts.Book

namespace VASS.Ordinary.Travel.Layer

variable {d p q r k m n L V l z : ℕ} {G w u v : List (Arc d)}
    {a : Arc d} {c : ℕ → Check d} {x : Row d} {j : Check d}
variable {s t b : List (Event d)} {f : Check d → List (Arc d)}


theorem port_inj (h : port k p = port n q) : k = n ∧ p = q := by
  have hs := congrArg stage h
  have ht := congrArg original h
  simp only [stage_port,original_port] at hs ht
  exact ⟨by omega,ht⟩

theorem port_ne (k p n q : ℕ) : port k p ≠ middle n q := by
  intro h
  have he := congrArg stage h
  rw [stage_port,stage_middle] at he
  omega

theorem from_port (ha : a ∈ graph G m c) (he : port k p = a.src) :
    (∃ b ∈ G, p = b.src ∧ a = copy k b) ∨ (p = (c k).pc ∧ a = debit k (c k)) := by
  rcases mem.mp ha with ⟨i,_,b,hb,rfl⟩|⟨i,_,rfl|rfl⟩
  · obtain ⟨rfl,hp⟩ := port_inj he
    exact Or.inl ⟨b,hb,hp,rfl⟩
  · obtain ⟨rfl,hp⟩ := port_inj he
    exact Or.inr ⟨hp,rfl⟩
  · exact (port_ne _ _ _ _ he).elim

theorem from_middle (ha : a ∈ graph G m c) (he : middle k p = a.src) :
    a = refund k (c k) := by
  rcases mem.mp ha with ⟨i,_,b,_,rfl⟩|⟨i,_,rfl|rfl⟩
  · exact (port_ne _ _ _ _ he.symm).elim
  · exact (port_ne _ _ _ _ he.symm).elim
  · have hs := congrArg stage he
    simp only [refund,stage_middle] at hs
    have : k = i := by omega
    subst i
    rfl

theorem walk_nil_pc (h : Walk G p [] q) : p = q := by cases h;rfl

theorem decode (h : Walk (graph G m c) (port k p) w (port n q)) :
    ∃ s, Script G p s q ∧ encode k s = w := by
  generalize hl : w.length = t
  induction t using Nat.strong_induction_on generalizing p k w with
  | h t ih =>
  cases w with
  | nil =>
    obtain ⟨_,rfl⟩ := port_inj (walk_nil_pc h)
    exact ⟨[],.nil _,rfl⟩
  | cons a w =>
    obtain ⟨he,ha,hw⟩ := Walk.cons_iff.mp h
    rcases from_port ha he with ⟨b,hb,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨s,hs,hv⟩ := ih _ (by simp [← hl]) (w := w) (p := b.dst) (k := k) hw rfl
      exact ⟨_,.edge hb hs,congrArg (List.cons _) hv⟩
    · cases w with
      | nil => exact (port_ne _ _ _ _ (walk_nil_pc hw).symm).elim
      | cons e w =>
        obtain ⟨he',ha',hw'⟩ := Walk.cons_iff.mp hw
        obtain rfl := from_middle ha' he'
        obtain ⟨s,hs,hv⟩ := ih _ (by simp [← hl]) (w := w) (p := (c k).pc) (k := k+1) hw' rfl
        exact ⟨.stop (c k)::s,.stop hs,by rw [encode,hv]⟩


def readCheck (a : Arc d) : Check d :=
  ⟨original a.src,original a.dst,fun i => (-a.change i).toNat⟩

@[simp] theorem read_debit (k : ℕ) (j : Check d) : readCheck (debit k j) = j := by
  simp [readCheck,debit,Check.bill]

theorem filtered (k : ℕ) (s : List (Event d)) :
    ((encode k s).filter tag).map readCheck = marks s := by
  induction s generalizing k with
  | nil => rfl
  | cons e s ih =>
    cases e <;> simp [encode,ih]

end VASS.Ordinary.Travel.Layer
