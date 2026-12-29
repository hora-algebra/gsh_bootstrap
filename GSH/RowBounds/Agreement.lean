module

public import GSH.RowBounds.Witness

@[expose] public section

/-!
Equal sectors give equal scalars in fixed coordinates. The first
normalized reference is variable, within one close radius; its bit
therefore determines its entire state. Subsequent references agree,
including the transition where the canonical reference is fixed.
-/
set_option autoImplicit false
namespace GSH.RowBounds
open GSH.High GSH.Scan
open GSH.Mix.Moving (Reading Reads Near)
variable {n k i : Nat} {τ a b t : Int} {A : Type}
    {f u : Line A} {j s : Family n} {F : Frame n τ k} {Z : Markers A F}

theorem tiny (h : F.band s a) (lt : s.h.val<i) (hi : i<n) :
    0≤a ∧ a≤(F.lev i).M+F.a := by
  have := F.prior_width (i:=i) (by omega)
  have := F.grow (show s.h.val+1≤i from lt) (by omega)
  have := F.band_width h
  omega

theorem narrow (x : F.band s a) (y : F.band s b) (early : ¬s.late=true) :
    a-b≤F.a := by
  simp [Frame.band,early] at x y
  omega

theorem diameter_src (x : F.band s a) (y : F.band s b) (lo : start s≤i) (hi : i<n) :
    a-b≤(F.lev i).M+F.a := by
  by_cases before : s.h.val<i
  · have := tiny x before hi
    have := tiny y before hi
    omega
  have early : ¬s.late=true := by
    intro h
    simp [start,h] at lo
    omega
  have := narrow x y early
  have := (F.general (i:=i) (by omega)).upper
  omega

theorem diameter_tgt (x : F.band j a) (y : F.band j b) (reg : ¬change j i) (hi : i<n) :
    backshift j i a-backshift j i b≤(F.lev i).M+F.a := by
  have := F.ap
  have := (F.general (i:=i) (by omega)).upper
  unfold backshift
  split
  · omega
  · next h =>
    by_cases late : j.late=true
    · have lt : j.h.val<i := by
        simp [change,late] at reg h
        omega
      have := tiny x lt hi
      have := tiny y lt hi
      omega
    have := narrow x y late
    omega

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
    have := diameter_src w.src v.src lo hi
    have := diameter_src v.src w.src lo hi
    have := w.run.bounds i (by omega)
    have := v.run.bounds i (by omega)
    unfold ref δ
    omega

theorem cap_eq (P : Sectors F) (err : w.error=v.error)
    (eq : P.sector t s j w.x w.l w.error=P.sector t s j v.x v.l v.error)
    (lo : start s≤i) (hi : i<n) :
    w.bound i=v.bound i := by
  rw [←err] at eq
  have common := P.common w.src w.tgt v.src v.tgt eq i
    (Nat.le_trans (first s).1 lo) hi
  unfold bound High.cap δ
  rw [w.clock,v.clock,Int.emod_emod_of_dvd _ (F.modulus (i:=i+1) hi),
    Int.emod_emod_of_dvd _ (F.modulus (i:=i+1) hi),←err,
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
end GSH.RowBounds
