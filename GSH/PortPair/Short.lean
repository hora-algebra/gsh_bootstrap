module

public import GSH.PortBridge.Quay
public import GSH.Mixed.ActiveFrame
public import GSH.Incidence.Mate

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Fixture GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

namespace PortRight
variable {A M Y : Type} {d L : Nat}
    {t u v w x y : Geom.Tape A M Y d} {f f' : Geom.Frame A M Y d}

theorem brief (ok : WellFormed L t) (small : headAt t<L) : seals t=0 := by
  induction ok with
  | nil => rfl
  | @letter a t _ ih =>
    have : headAt (.letter a::t)=headAt t+1 := rfl
    exact ih (by omega)
  | @frame f t good _ ih =>
    rw [head_advance] at small
    have lim := Nat.lt_of_le_of_lt (Nat.le_add_left ..) small
    rw [seals_append,Frame.seals_emit,ih lim]
    split
    · next hard =>
      have := (good.pure (Kind.active hard)).1
      have : headAt f.emit=f.writing.length := by simp [headAt]
      omega
    rfl

theorem before_active (live : f.kind≠.passive) (valid : f.Admissible L)
    (ok : WellFormed L (u++f.emit++v)) (pos : 0<L) :
    WellFormed L u := by
  have a : ActiveFrame L (u++f.emit++v) u f v := ⟨rfl,live,valid⟩
  obtain ⟨k⟩ := (finish_here a.text).display ok
  have b : ActiveFrame L (u++f.emit++v) k.pre k.frame v :=
    ⟨k.eq,k.kind ▸ live,k.valid⟩
  have he : endAt u f=endAt k.pre k.frame := by
    have := k.place
    unfold endAt headAt at this ⊢
    unfold width at this
    omega
  have := a.length
  have := b.length
  rcases a.order b with e|⟨eq,_⟩|e
  · omega
  · exact eq.symm ▸ k.prefix_ok
  omega

end PortRight
end
end GSH.Mixed.Cold

