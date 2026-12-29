module

public import GSH.Dispatch.Detailed

@[expose] public section

/-!
§11.3, active placements with a calibrated coarse address.
Every copy has a real arithmetic witness, with the near-veto
data and the full probe demands. Earlier copy losses can be
included independently.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed.PacketSpec Beacon Orbit Tuning Mix.Residues
open scoped Classical
noncomputable section
variable {A M V : Type} {p : Param} {U : Tables p} {n : Nat} {D : Ports U n}
    {L : Lamp A} {a : Factors L} {f g : High.Line A} {d b c z t j k ε q l r δ : Int}
open Pinning Pinning.Assembly Pilot Physical
variable {E : Type} {n₀ k₀ : Nat} {τ : Int} {P : Config E n₀ τ}
  {B : Assembly P A k₀} {η : Int} {idx : P.J} {b₀ : P.B} {o : Int}
  {role : Role n₀} {draft : B.Draft η role idx b₀ o} {R : Request draft}
  {veto display spots : Int → Prop} {prot : Protection B veto display}
namespace Clock
variable (C : Clock D a) {x : Int} {w : D.Request}

def Trial (R : Request draft) (w : D.Request) (f : High.Line A)
    (veto : Int → Prop) (t d δ x c : Int) :=
  ∃ i tag y, R.Issued i tag (c-x) y ∧ (∀ j, veto j → ¬B.marked j tag.1) ∧
    C.fixed w c t ∧ C.ready w δ (L.right f) c ∧ L.tests d L.m f c

theorem all_active (tune : Tune P a) (pd : 0<d) (small : Narrow L f d δ spots)
    (ref : ∀ y, distant L f δ spots y → y=t) (w : D.Request)
    (use : R.Uses prot) (early : role=.ordinary ⟨R.hint,false⟩)
    (covers : ∀ i t u y, R.Issued i t u y → spots (x+u))
    (room : reserve n L.k < P.copies) :
    many n L.k (C.Trial R w f veto t d δ x) := by
  obtain ⟨m,yes,centers⟩ := C.center small ref w
  obtain ⟨o,pin⟩ := tune.pin x m
  obtain ⟨l,many⟩ := use.active early o
  let taken (i : Fin P.copies) (c : Int) := ∃ t y, R.Issued i t (c-x) y
  have empty : Mix.Small (fun _ : Fin P.copies => False) 0 :=
    ⟨[],Nat.le_refl _,fun _ h => h.elim⟩
  apply abundant empty (by simpa) (R:=taken)
  · intro i _
    obtain ⟨s,clear⟩ := many i
    obtain ⟨v,u,y,g,hit,inside,h⟩ :=
      detailed tune pd (C.cohort small w) yes pin s (covers i)
    have fix : C.fixed w (x+u) t := by
      obtain ⟨lo,hi⟩ := inside
      have := tune.reading
      exact centers (x+s.base) (x+u) (pin s.a) (by omega) (by omega)
    obtain ⟨e,tests⟩ := C.accepts w (Int.le_refl _) h
    have base : R.Issued i v (x+u-x) y := by rwa [show x+u-x=u by omega]
    exact ⟨x+u,⟨v,y,base⟩,i,v,y,base,fun j e => hit.symm ▸ clear j e,fix,e,tests⟩
  · rintro _ _ _ ⟨_,_,u⟩ ⟨_,_,v⟩
    exact u.injective v rfl

end Clock
end
end GSH.Dispatch
