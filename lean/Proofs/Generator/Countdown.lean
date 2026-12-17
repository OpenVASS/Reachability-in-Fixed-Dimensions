import Proofs.Generator.Inner

/-!
The top digit never occupies a counter. The printer emits a descending
sequence of blocks, each using the new top value. The final optional
gather puts the exact run's entire scale in m for matching.
-/

namespace VASS.Gen

open Action

def kappa (n : ℕ) := 8*(n+3)

def block (n t : ℕ) := burn (kappa n) n n t ;;ₐ inner (kappa n) n t

def countdown (n : ℕ) := Writes.descending (block n)

def collect : Action Core := localize (finish (fun _ => gather)) 0

def generate (n t : ℕ) := countdown n t ;;ₐ collect

theorem block_code (n : ℕ) : CCode n (block n) :=
  (burn_code (kappa n) (le_refl n)).seq (inner_code _ n)

theorem countdown_code (n : ℕ) : CCode n (countdown n) := by
  intro X V top ht
  apply (block_code n (Arithmetic.index (V := V))).mono
  exact fun _ _ h => h.down ht

theorem generate_code (n : ℕ) : CCode n (generate n) := by
  intro X V top ht
  apply ((countdown_code n ht).and
    (LCode.finish gather_code n (Arithmetic.const (V := V) 0))).mono
  exact fun _ _ h => h.1.seq h.2

theorem block_sound {n t : ℕ} {u v : Core} (h : block n t u v) (ha : Form n (t+1) u) :
    Form n t v := by
  obtain ⟨x,e,g⟩ := h
  have he : Before n t n u := by
    refine ⟨ha.1,?_⟩
    rw [← ha.1,boost_append]
    exact ha.2
  exact inner_sound (κ := kappa n) le_rfl g (burn_sound le_rfl le_rfl e he)

theorem countdown_sound {n t : ℕ} {u v : Core} (h : countdown n t u v)
    (ha : Form n t u) : Form n 0 v := by
  induction t generalizing u with
  | zero => change u = v at h;exact h ▸ ha
  | succ t ih =>
    obtain ⟨x,e,g⟩ := h
    exact ih g (block_sound e ha)

theorem generate_sound {n t : ℕ} {u v : Core} (h : generate n t u v)
    (ha : Form n t u) : Form n 0 v := by
  obtain ⟨x,e,hl,hc,g⟩ := h
  obtain ⟨hn,hx⟩ := countdown_sound e ha
  change x.1 = v.1 at hc
  refine ⟨hl ▸ hn,?_⟩
  rw [← hl,← hc]
  obtain ⟨hb,_,he⟩ := (gather_safe _).run g hx.1
  exact ⟨hb,hx.2.trans he⟩

theorem block_full {n t z : ℕ} {a : Bank} (ha : Tight (blank n ++ [t+1]) 0 z a) :
    ∃ b : Bank, Path (block n t) ((0,z,0),blank n,a)
      ((0,H (kappa n) (n+1) z,0),blank n,b) ∧
      Tight (blank n ++ [t]) 0 (H (kappa n) (n+1) z) b := by
  obtain ⟨b,e,hb⟩ := burn_full (κ := kappa n) (t := t) (d := []) (z := z)
    (a := a) le_rfl (le_refl n) rfl ha
  obtain ⟨c,g,hc⟩ := inner_full (κ := kappa n) le_rfl n [] rfl _ _ hb
  rw [stack_zero,List.append_nil] at g hc
  rw [List.append_nil] at e
  exact ⟨_,e.seq g,hc⟩

theorem countdown_full {n t z : ℕ} {a : Bank} (ha : Tight (blank n ++ [t]) 0 z a) :
    ∃ b : Bank, Path (countdown n t) ((0,z,0),blank n,a)
      ((0,(H (kappa n) (n+1))^[t] z,0),blank n,b) ∧
      Tight (blank n ++ [0]) 0 ((H (kappa n) (n+1))^[t] z) b := by
  induction t generalizing a z with
  | zero => exact ⟨_,Multiples.all (fun _ _ => rfl),ha⟩
  | succ t ih =>
    obtain ⟨b,e,hb⟩ := block_full ha
    obtain ⟨c,g,hc⟩ := ih hb
    rw [Function.iterate_succ_apply]
    exact ⟨_,e.seq g,hc⟩

theorem generate_full {n t z : ℕ} {a : Bank} (ha : Tight (blank n ++ [t]) 0 z a) :
    ∃ b : Bank, Path (generate n t) ((0,z,0),blank n,a)
      ((0,(H (kappa n) (n+1))^[t] z,0),blank n,b) ∧
      Tight (blank n ++ [0]) 0 ((H (kappa n) (n+1))^[t] z) b ∧ b.t = 0 ∧ b.park = 0 := by
  obtain ⟨b,e,hb⟩ := countdown_full ha
  have hc : Path collect ((0,(H (kappa n) (n+1))^[t] z,0),blank n,b)
      ((0,(H (kappa n) (n+1))^[t] z,0),blank n,ready b) :=
    Multiples.mono (gather_full hb.1.1) fun _ _ h => ⟨rfl,rfl,h⟩
  exact ⟨_,e.seq hc,(start_full hb).2,rfl,rfl⟩

end VASS.Gen
