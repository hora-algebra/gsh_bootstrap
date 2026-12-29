module

public import GSH.Lanes.Route

@[expose] public section

set_option autoImplicit false
namespace GSH.Lanes
open GSH.Recall GSH.Mixed GSH.Mixed.PacketSpec GSH.Dispatch GSH.Beacon
open scoped Classical
noncomputable section

variable {A B : Line} {I : Type} {p : Param} {F : GSH.Control.Book I}
    {P : Path A} {Q : Path B} {U : Tables p} {C : Catalog p}
    {n m i j k l q z r x y base other δ h d : Nat}
    {D : Intervals l} {post : Option Nat}

namespace Route
variable (d₀ : Route P B n m j q)
include d₀

theorem witness (hist : P.Witness r d i q) (order : j≤i) :
    d₀.portion.Witness r d (i-j) (q-j) := by
  have lt := hist.order
  have := hist.mature
  have := hist.young
  have step : j+(q-j)=q := by omega
  have st : j+(i-j)=i := by omega
  refine ⟨⟨by omega,Nat.le_refl _,?_,?_⟩,?_,by omega,by omega⟩
  · change P.general (j+(q-j))=false
    rw [step]
    exact hist.regular
  · change P.floor (j+(q-j-1))-j≤i-j
    rw [show j+(q-j-1)=q-1 by omega]
    exact Nat.sub_le_sub_right hist.accessible _
  · change B.post (move _ _ (P.time (j+(i-j))))=true
    rw [st]
    exact d₀.post _ order (Nat.le_of_lt lt) hist.raw

theorem band (u : P.InBand δ h j q)
    (diff : B.clock δ (move n m (P.time j))+P.cost δ q=
        B.clock δ (move n m (P.time q))+P.cost δ j) :
    d₀.portion.InBand δ h 0 (q-j) := by
  unfold Path.InBand Path.cost
  rw [d₀.at_left,d₀.at_right]
  obtain ⟨a,b⟩ := u
  omega
end Route

theorem longEnough (measured : A.Measured δ z)
    (u : P.InBand δ h j q) (before : j<q) (live : q≤P.last) :
    h≤q-j := by
  have := P.cost_upper measured (Nat.le_of_lt before) live
  have := u.1
  apply Nat.le_of_mul_le_mul_right _ measured.pos
  omega

end
end GSH.Lanes
