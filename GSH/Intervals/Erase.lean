module

public import GSH.Intervals.Table

@[expose] public section

/-! Whole pad deletions preserve every actual entry at a
fixed pair of bounded offsets. -/
set_option autoImplicit false
namespace GSH.Intervals
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
open Survey
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}
open Dispatch Terminal
variable {J I Z : Type} {a₀ : Beacon.Tables p} {l₀ c₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {γ : Orbit.Lamp A}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N} {ρ : CountClock.Pitch π}
    {j₀ u₀ : Int} {E₀ : Terminal.Early γ C₀}

theorem periodic (B : Circuit γ C₀ N) (ρ : CountClock.Pitch π)
    (eq : x=y+e*(ρ.q*N.s.period)) : B.record ρ x=B.record ρ y := by
  have v : N.view ρ x=N.view ρ y := by
    have p := N.drop ρ (n:=x) (m:=0) (u:=y) (z:=e) (by rw [Int.mul_zero,Int.zero_add];exact eq)
    rwa [Int.mul_zero,Int.zero_add] at p
  apply Prod.ext
  · funext k; exact CountClock.Machine.action_equal v
  funext t
  unfold Circuit.record
  dsimp only
  apply decide_eq_decide.mpr
  apply Terminal.repeated
  rw [eq,Int.mul_left_comm e ρ.q,
    show y+ρ.q*(e*N.s.period)-B.reach=y-B.reach+ρ.q*(e*N.s.period) by omega,
    Int.add_mul_ediv_left _ _ (Int.ne_of_gt ρ.pos),Int.add_mul_emod_self_right]

theorem record (B : Circuit γ C₀ N) (ρ : CountClock.Pitch π)
    (pitch : (U.frame.q.val:Int)=ρ.q)
    (multiple : N.s.period∣(g.period:Int)) (r i : Nat) (z : Int) :
    B.record ρ (ρ.q*(U.run.count R)+ (U.nominalStart-i+r-U.nominalStop-z)) =
      B.record ρ (r-(i+z:Int)) := by
  have div : N.s.period∣(U.erased:Int) := Int.dvd_trans multiple
    (Int.natCast_dvd_natCast.mpr (Plan.del_divides _ _))
  have period : U.frame.q.val=U.run.q := U.ok.frame_q
  obtain ⟨k,d⟩ := div
  have h := U.width
  rw [←period,pitch,d,Int.sub_mul,Int.mul_comm _ ρ.q,Int.mul_comm _ ρ.q,
    Int.mul_comm N.s.period k,Int.mul_left_comm ρ.q] at h
  apply periodic (e:=k)
  omega

end
end GSH.Intervals
