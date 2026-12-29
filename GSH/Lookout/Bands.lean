module

public import GSH.Lookout.Stock

@[expose] public section

/-! Ordinary positions have a spare width even in the final
late trial. The last digit of the signed band is strictly
less than the full width. -/
set_option autoImplicit false
namespace GSH.Scaled.Root
open Ordinary
variable {τ : Int} {k i j : Nat} {x α g : Int} (R : Root τ k)

theorem extra_border (j h : Nat) (d : Signed (R.width (j+1)) x)
    (gg : Signed R.Q g) (aa : Digit R.D α) :
    R.cut (j+1) h x g α+R.a.init<(R.a.lev (j+1)).W := by
  have after := Int.mul_le_mul_of_nonneg_left
    (show x+1≤R.a.w (j+1) from d.2) (Int.le_of_lt (R.a.unit_pos (j+1)))
  rw [Int.mul_add,Int.mul_one] at after
  have dup : R.a.unit (j+1)=2*(R.a.lev (j+1)).T := rfl
  have e := R.a.initial_lt j
  have f := (R.offset_le gg aa).2
  have z := R.a.pos 0
  unfold Ordinary.Scale.init at e
  rw [cut_eq,Ordinary.Scale.bias,Ordinary.Scale.biasP,virtual]
  unfold Ordinary.Scale.init
  omega
end GSH.Scaled.Root

namespace GSH.Pinning.Assembly
open Scaled Physical Stages FineSignal Coarse
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    (B : Assembly P A k)
    {z : Int} {t : B.F.Tag} {x : B.W.P.Arm}

theorem late_margin (u : B.W.P.left x) {j : Nat} (e : index x.t.1=j+1) :
    B.W.P.physical x+B.F.a<(B.F.lev (j+1)).W := by
  obtain ⟨v,d,m⟩ := Wiring.physical u
  rw [e] at d m
  rw [m]
  exact B.G.B.R.extra_border j (B.G.hint x.t).val d (Wiring.guarded u) (Wiring.alpha u)

theorem band_margin (l : B.F.L t z) {family : High.Family n}
    (e : (B.F.info t).1=.ordinary family) :
    z+P.pad≤(B.F.lev (family.h.val+1)).W := by
  have bound := B.lower_bound
  cases use : family.late with
  | true =>
    obtain ⟨a,rfl,rfl,u⟩ := l
    have m : index a.t.1=family.h.val+1 := by
      change role a.t.1 (B.G.hint a.t)=_ at e
      rw [←recover a.t.1 (B.G.hint a.t),e]
      simp only [stage,use,ite_true]
      unfold index Scaled.late
      simp only
      repeat' split
      all_goals omega
    exact Int.le_trans (Int.add_le_add_left (Int.le_of_lt bound) _) (Int.le_of_lt (B.late_margin u.1.1 m))
  | false =>
    have m := Physical.Band.plain ((B.F.left l).2.2 family e) use
    unfold High.Frame.band at m
    rw [ite_eq_right (by simp [use])] at m
    rcases B.F.strong family.h.isLt with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
    omega

end GSH.Pinning.Assembly

