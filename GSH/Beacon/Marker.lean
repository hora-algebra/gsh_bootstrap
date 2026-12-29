module

public import GSH.Beacon.Opening

@[expose] public section

/-!
A cut may hide the window of a microscopic marker in its last
k letters. Compare to the coarse addresses on that strip.
Outside it there is a direct reading or a signed difference.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}
open Mix.Microscopic
variable {B n : Nat}
namespace Channel
variable (D : Channel A B n) {v : D.Raw} {d t r x y k : Int} {a b : A} {s : Fin n}
variable {M : Int → Prop} {δ h c t u : Int}

def broad (Z : D.Coarse k) (r : Int) (v : D.Raw) :=
  ∃ j, Carry.Close Z.order r (Z.addr j) (3*k) ∧ j.1=v

def coarse (Z : D.Coarse k) (d : Int) (i : D.Mark) :=
  Carry.Close Z.order d (Z.addr i) k

def evident (M : Int → Prop) (h c k : Int) :=
  ∃ t, Next M h t ∧ t≤c-k

def earlier (M : Int → Prop) (Z : D.Coarse k) (δ h c : Int) (v : D.Raw) :=
  (∃ t, Next M h t ∧ t≤c-k ∧ D.direct (t-h) v) ∨
  (¬evident M h c k ∧ (D.jump (c-h) v ∨ (δ≤3*(c-h) ∧ D.broad Z (c-h) v)))

theorem first {h t u : Int} (a : Next M h t) (b : Next M h u) : t=u :=
  Int.le_antisymm (a.2.2 _ b.1 b.2.1) (b.2.2 _ a.1 a.2.1)

theorem next_of {h t c : Int} (a : Next M h t) (hc : h≤c) (ct : c≤t) :
    Next M c t :=
  ⟨a.1,ct,fun _ eq e => a.2.2 _ eq (Int.le_trans hc e)⟩

theorem reveal_earlier {Z : D.Coarse k} {i j : D.Mark} (hk : 0≤k)
    (a : Next M h t) (b : Next M c u) (margin : 10*k<δ)
    (gap : δ≤3*(c-h)) (hit : D.hitY (u-c) i) (chosen : D.hitY (t-h) j)
    (wide : δ≤5*(t-h) → D.coarse Z (t-h) j) :
    D.earlier M Z δ h c j.1 := by
  by_cases left : t≤c-k
  · exact Or.inl ⟨_,a,left,_,chosen,rfl⟩
  refine Or.inr ⟨?_,?_⟩
  · rintro ⟨w,e,r⟩
    exact left ((first e a) ▸ r)
  · by_cases after : c≤t
    · have eq := first b (next_of a (by omega) after)
      subst u
      apply Or.inl
      apply D.matchY (i:=i) _ chosen
      rw [show t-h-(c-h)=t-c by omega];exact hit
    · have e := wide (by omega)
      have j' : Carry.Close Z.order (c-h) (t-h) k := Carry.Close.near (by omega) (by omega)
      exact Or.inr ⟨gap,j,(j'.trans e).mono (by omega),rfl⟩

theorem broad_cost (Z : D.Coarse k) (b : Int) (hk : 0≤k) :
    Mix.Small (fun s => ∃ i : D.Mark, ∃ r v, i.2=s ∧
      D.coarse Z (b-r) i ∧ D.broad Z r v) 2 := by
  have e := Z.two (r:=4*k) b (by rw [Z.stride];omega)
  apply (e.image Prod.snd).implies
  rintro s ⟨i,r,v,rfl,a,j,t,_⟩
  refine ⟨i,⟨some j,none,by simp,?_⟩,rfl⟩
  simp only [Book.atOpt,value,Int.sub_zero]
  simpa only [Int.sub_add_cancel,show k+3*k=4*k by omega] using a.add t

def Separate (k : Int) (c : Fin n → Int) :=
  ∀ s w, c s≤c w → c w≤c s+2*k → s=w

theorem strip {c : Fin n → Int} (sep : Separate k c) (t : Int) :
    Mix.Small (fun s => c s-k<t ∧ t<c s) 1 := by
  apply Mix.Small.unique
  intro i j e f
  by_cases le : c i≤c j
  · exact sep _ _ le (by omega)
  · exact (sep _ _ (by omega : c j≤c i) (by omega)).symm

end Channel

end
end GSH.Beacon
