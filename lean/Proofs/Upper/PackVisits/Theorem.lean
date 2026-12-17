import Proofs.Upper.PackVisits.Block

/-! The number of visited blocks, counted separately in
each required section, suffices for all the letter witnesses. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection

variable {d P L M a b c e h i j k l n r X M' h' n' : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D : Finset (Fin d)}
    {x y z : Stock d} {p q m t : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}

namespace Plain

variable {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
variable {u v w : List (Stock d)} {s : Stock d} {us vs : List (Visit d P)} {I : Letter d P}
variable {es gs : List (Visit d P)} {Ω : Finset (Letter d P)} {N Q : ℕ}

theorem pack_visits : PackVisits := by
  intro d P a b n G A cs hv hp hb
  induction hb generalizing a with
  | nil => exact ⟨[],.refl hv hp,le_rfl⟩
  | cons hc _ ih =>
    obtain ⟨i,hh,hh'⟩ := hv.divide
    obtain ⟨hl,hr⟩ := hp.divide
    obtain ⟨ds,hd,hd'⟩ := one_block hh hl hc
    obtain ⟨us,hu,hu'⟩ := ih hh' hr
    exact ⟨_,hd.append hu,by rw [List.length_append];omega⟩

theorem pack_sections : PackSections := by
  intro d P a b n k G A cs Ω hv hp hb hs
  induction hs generalizing a with
  | nil => exact ⟨[],.refl hv hp,Nat.zero_le _,.nil⟩
  | cons hf _ ih =>
    obtain ⟨i,hh,hh'⟩ := hv.divide
    obtain ⟨hl,hr⟩ := hp.divide
    obtain ⟨hb₁,hb₂⟩ := hb.split
    obtain ⟨ds,hd,hd'⟩ := pack_visits _ _ _ hh hl hb₁
    obtain ⟨us,hu,hu',hs'⟩ := ih hh' hr hb₂
    exact ⟨_,hd.append hu,by rw [List.length_append,Nat.succ_mul];omega,
      .cons (hd.full hf) hs'⟩

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
