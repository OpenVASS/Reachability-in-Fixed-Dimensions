import Proofs.Upper.Junction.Names

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : Arc d}

open Bounds

theorem chain_flat {l : List Unit} (h : Trace (piece G x Q M) y l z) :
    Flat G y z (l.length*M+1) := by
  induction h with
  | nil => simpa using Flat.nil G _
  | cons ha _ ih =>
    apply (ha.2.2.2.append ih).weaken
    rw [List.length_cons,Nat.succ_mul];omega

theorem shallow_size (a : ℕ) :
    ∃ c, ∀ s, Key.bound s s s * elementary a s + 1 ≤ elementary c s := by
  have h := elementary_start (id : ℕ → ℕ)
  have ht := h.add (.const 1)
  have hn : Within (elementaryFamily id) (fun s => Key.bound s s s) :=
    (h.mul (h.mul (h.mul (ht.mul ht)))).add (.const 1)
  exact (hn.mul (h.elementary a)).add (.const 1)

theorem shallow_scheme : ShallowScheme := by
  obtain ⟨a,ha⟩ := strip_scheme
  obtain ⟨c,hc⟩ := shallow_size a
  refine ⟨c,?_⟩
  intro d G w x y B L hd hl hv hg hw hr hs
  have ht : Covers G B (elementary a (L+B)) := by
    intro y z u i h hret hi hb hx
    exact ha G u y z i B L hd hl hv hg h hret hi hb.le hx
  obtain ⟨l,h⟩ := pieces ht hv hw hs hr (Located.initial G x) (.inl rfl)
  obtain ⟨u,hu,hm⟩ := Key.trim hg hl h
  have hL := Nat.le_add_right L B
  have hd' := hd.trans hL
  have hb : Key.bound d L (B+L) ≤ Key.bound (L+B) (L+B) (L+B) := by
    rw [add_comm B L]
    exact Nat.succ_le_succ (Nat.mul_le_mul hL (Nat.mul_le_mul hd' (Nat.mul_le_mul hd' le_rfl)))
  exact (chain_flat hu).weaken ((Nat.succ_le_succ (Nat.mul_le_mul_right _ (hm.trans hb))).trans
    (hc (L+B)))

end VASS.Ordinary.Raw.Plane
