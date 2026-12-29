module

public import GSH.Tuning.Stride

@[expose] public section

/-! Interface to the pinning assembly with arbitrary late guards and copy budgets. -/
set_option autoImplicit false
namespace GSH.Tuning
open Orbit Pilot Pinning Mix.Residues
variable {A E : Type} {n k K m : Nat} {τ u v w M b F P : Int}


theorem compatible (Y : Base E n K m) (a : Early u v w M b)
    (j : Mark A M b Y.Y.N) (c : Pair M b Y.Y.N F P)
    (D : Plan E n τ) (e : (m:Int)=M*b)
    (width : Width M b F P Y.Y.N D.d) (size : j.R+12*b≤D.cutoff)
    (order : M*(F*P)*b∣D.multiplier) :
    Tune (D.config Y) (j.factors a D.cutoff size c) :=
  ⟨e,j.narrow,j.reading,c.fine,width.ample,width.factor,j.token,width.room,rfl,
    Int.dvd_trans order (extra_div ..),Int.dvd_trans order (Int.dvd_mul_left ..)⟩

end GSH.Tuning
