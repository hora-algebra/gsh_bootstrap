module

public import GSH.Assimilation.Repeat

@[expose] public section

/-! We use the ordered product including stamps to pay a
direct instruction. In the agreement case, equality of this
product is needed only if the local tables agree. -/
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

def Outcome (T : Avoider.Action A M V) (name : Call p M V) (φ : H → H)
    (w w' : M) (u u' : Steady p M V H) :=
  Station.payment (T:=T) name none w' u' ∨
    w=w' ∧ u'.redirect (some ∘ φ)=u

namespace Complies

theorem extend (k : Complies S t φ ans ans') (b : M) :
    Complies S t φ (Station.extend T ans b) (Station.extend T ans' b) := by
  rcases k with same|force
  · exact Or.inl (congrArg (fun s => Station.extend T s b) same)
  exact Or.inr force

theorem direct_signal
    (h : Sends T (request (S.west t) (S.east t)) none
      (renameAnswer (some ∘ φ) ans').signal) :
    Sends T (request (S.west t) (S.east t)) none ans'.signal := by
  obtain ⟨a,b,d⟩ := h
  refine ⟨a,?_,d⟩
  change ans'.signal.start.bind (some ∘ φ)=none at b
  cases e : ans'.signal.start with
  | none => rfl
  | some u => rw [e] at b;contradiction

theorem answer (k : Complies S t φ ans ans')
    (product : renameAnswer (some ∘ φ) ans'=ans → w=w') :
    Outcome T (S.read t) φ w w' (settle K ans w) (settle K ans' w') := by
  rcases k with same|force
  · right
    have e := product same
    refine ⟨e,?_⟩
    rw [←remap_settle,same,e]
  left
  exact direct K _ (direct_signal force) _

theorem splice (k : Complies S t φ (S.result c f z δ) (S.result c' f' z' δ'))
    (room : (S.F.lev K.n).M≤δ) (room' : (S.F.lev K.n).M≤δ')
    (hi : δ≤b) (hi' : δ'≤b')
    (letters : block T f δ b=block T f' δ' b')
    (product : block T f 0 δ=block T f' 0 δ' → w=w') :
    Outcome T (S.read t) φ w w' (S.issued c f z b w) (S.issued c' f' z' b' w') := by
  have step : (S.result c f z δ).product T=(S.result c' f' z' δ').product T → w=w' := by
    rw [Station.result,Station.result,S.G.out_product _ room,S.G.out_product _ room']
    exact product
  rw [issued,issued,S.extension c room hi,S.extension c' room' hi',letters]
  rcases k with same|forced
  · exact (Complies.extend (Or.inl same : Complies S t φ (S.result c f z δ)
      (S.result c' f' z' δ')) _).answer (fun _ => step (by rw [←same];rfl))
  apply Or.inl
  exact direct K (Station.extend T (S.result c' f' z' δ') _) (direct_signal forced) _

end Complies

end
end GSH.Assimilation
