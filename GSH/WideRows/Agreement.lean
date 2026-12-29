module

public import GSH.WideRows.Witness

@[expose] public section

/-!
Equal sectors give equal scalars in fixed coordinates. The first
normalized reference is variable, within one close radius; its bit
therefore determines its entire state. Subsequent references agree,
including the transition where the canonical reference is fixed.
-/
set_option autoImplicit false
namespace GSH.WideRows
open GSH.RowBounds GSH.High GSH.Scan
open GSH.Mix.Moving (Reading Reads Near)
variable {n k i : Nat} {τ a b t : Int} {A : Type}
    {f u : Line A} {j s : Family n} {F : Frame n τ k} {Z : Markers A F}

namespace Witness
variable (w v : Witness Z j f t s)

theorem near (lo : start s≤i) (hi : i<n) :
    Near (F.lev (i+1)).rho (w.canonicalRef i) (v.canonicalRef i) := by
  have h := positive F hi
  unfold canonicalRef Near
  split
  · omega
  · next reg =>
    have b := (F.strong hi).rho
    have := F.ap
    have := diameter_tgt w.tgt v.tgt reg hi
    have := diameter_tgt v.tgt w.tgt reg hi
    have := diameter w.src v.src lo hi
    have := diameter v.src w.src lo hi
    have := w.run.bounds i (by omega)
    have := v.run.bounds i (by omega)
    unfold ref δ
    omega

theorem cap_eq (err : w.error=v.error)
    (eq : Ordinary.Sectors.sector F t s j w.x w.l w.error=Ordinary.Sectors.sector F t s j v.x v.l v.error)
    (lo : start s≤i) (hi : i<n) :
    w.bound i=v.bound i := by
  rw [←err] at eq
  have common := WideRows.common w.src w.tgt v.src v.tgt eq i
    (Nat.le_trans (first s).1 lo) hi
  unfold bound High.cap δ
  have div := F.chain (i:=i+1) hi (Nat.le_refl _)
  rw [←Int.emod_emod_of_dvd w.z div,←Int.emod_emod_of_dvd v.z div,
    w.clock,v.clock,Int.emod_emod_of_dvd _ div,Int.emod_emod_of_dvd _ div,←err,
    Int.add_comm w.x (t-w.l),Int.add_comm v.x (t-v.l)]
  omega

theorem next (prev : w.state i=v.state i) :
    w.canonicalRef (i+1)=v.canonicalRef (i+1) := by
  unfold canonicalRef
  split
  · rfl
  · next reg =>
    have eq := congrArg Reading.answer prev
    simp only [state,move,reading,δ,steady reg] at eq
    unfold ref δ
    omega

theorem det (hp : Pure F j f) (ok : Models F j f u)
    (same : ∀ i, start s≤i → i<n → w.bound i=v.bound i)
    (bit : (w.state (start s)).back=(v.state (start s)).back)
    (lo : start s≤i) (hi : i<n) : w.state i=v.state i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have x := w.post hp ok lo hi
    have y := v.post hp ok lo hi
    rw [same i lo hi] at x
    have := positive F hi
    have spaced := separated (Z i) (f:=template f u j i)
      (ρ:=(F.lev (i+1)).rho) (by omega)
    by_cases eq : i=start s
    · exact x.eq_of_back y spaced (w.near v lo hi) (by rw [eq];exact bit)
    · cases i with
      | zero => omega
      | succ i =>
        have prev := ih i (by omega) (by omega) (by omega)
        rw [w.next v prev] at x
        exact x.unique y spaced (by unfold Near; omega)

end Witness
end GSH.WideRows
