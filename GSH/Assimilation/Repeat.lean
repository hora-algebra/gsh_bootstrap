module

public import GSH.Incidence.Redirect
public import GSH.Dispatch.Far

@[expose] public section

/-! On an agreement, compare an intended computation to the
one obtained on an arbitrary splice. The direction of the map
of addresses is from the splice to the intended computation. -/
set_option autoImplicit false
namespace GSH.Assimilation
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V H : Type} {T : Avoider.Action A M V} {p : Param}
  {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
open Pulse High Scan Pinning PowerTrials
variable {E : Type} {K : Dispatch.Service T p} {P : Config E K.n K.τ}
  {a z x y r ρ δ m : Int} {f h : High.Line A}
open Dispatch Dispatch.Station Mix.Period
variable {S : Dispatch.Station K P} {c c' : Calls p M V H K.n}
  {i : In p V} {o : Out p M V} {t t' : S.tag} {point : Option H}
  {j j' : P.J} {family : Family K.n} {name : Call p M V}
  {veto display : Int → Prop} {role : Physical.Role K.n}
  {x' z' δ' m' b b' : Int} {f' : High.Line A}
  {φ : H → H} {w w' : M} {ans ans' : Dispatch.Reading p V H M K.n}

def Repeat (S : Station K P) (φ : H → H)
    (c c' : Calls p M V H K.n) (z z' : Int) :=
  S.screen (c'.redirect (some ∘ φ)) z'=S.screen c z

theorem repeat_of (l : S.F.L t x) (l' : S.F.L t x') (r : S.F.R t y)
    (s : x+y=z) (s' : x'+y=z')
    (same : c'.redirect (some ∘ φ)=c) : Repeat S φ c c' z z' := by
  subst z;subst z'
  rw [Repeat,same,screen,screen,(S.F.agree l r).2.2.1,(S.F.agree l' r).2.2.1]

abbrev Complies (S : Station K P) (t : S.tag) (φ : H → H)
    (ans ans' : Dispatch.Reading p V H M K.n) :=
  Pulse.Compatible T (request (S.west t) (S.east t)) ans (renameAnswer (some ∘ φ) ans')

theorem ordinary
    (offer : S.Real c name f z family veto display t x y)
    (read : Repeat S φ c c' z z') (left : S.G.left t x' (cut f' 0 x'))
    (sum : x'+y=z') (common : Same 0 (30*S.F.N) (shift f x) (shift f' x'))
    (lo : 10*S.F.N≤r) (hi : r≤24*S.F.N) :
    Complies S t φ (S.result c f z (x+r)) (S.result c' f' z' (x'+r)) := by
  obtain ⟨_,_,_,_,_,_,_,_,each⟩ := offer
  unfold Complies
  rw [←S.same_result]
  apply ((each _ common).2 _ lo hi)
  rw [Station.result,show S.screen (c'.redirect (some ∘ φ)) z'=S.screen c z from read]
  exact S.G.truthful _ left (fun _ _ _ => rfl) sum

theorem extra
    (l : West (S.X.atKey j) S.B t x δ m (cut f 0 δ))
    (l' : West (S.X.atKey j') S.B t x' δ' m' (cut f' 0 δ'))
    (e : East (S.X.atKey j) S.B t y m h)
    (e' : East (S.X.atKey j') S.B t y m' h)
    (sum : x+y=z) (sum' : x'+y=z')
    (read : Repeat S φ c c' z z') (nonneg : 0≤r)
    (common : Same 0 r (shift f δ) (shift f' δ')) :
    Complies S t φ (S.result c f z (δ+r)) (S.result c' f' z' (δ'+r)) := by
  have cut : block T f δ (δ+r)=block T f' δ' (δ'+r) := by
    have eq := cut_same common
    rw [cut_shift,cut_shift,Int.add_zero,Int.add_zero] at eq
    exact congrArg T.prod eq
  left
  rw [←S.same_result,Station.result,Station.result,show S.screen (c'.redirect (some ∘ φ)) z'=S.screen c z from read]
  refine (West.replay (S.screen c z).rule l' e' sum' (by omega : δ'≤δ'+r)).symm.trans ?_
  refine Eq.trans ?_ (West.replay (S.screen c z).rule l e sum (by omega : δ≤δ+r))
  rw [cut]
  rfl

end
end GSH.Assimilation
