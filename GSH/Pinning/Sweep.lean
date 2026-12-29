module

public import GSH.Pinning.Active
public import GSH.Mix.Bands

@[expose] public section

/-!
The eight separated zones are literal sets of offers, rather
than intervals of hypothetical displacements. A geometry proof
can use interval bounds to count losses and still ask for an
actual surviving tag at the chosen residue.
-/
set_option autoImplicit false
namespace GSH.Pinning.Assembly.Request.Sweep
open Scaled Physical Stages FineSignal Coarse Mix.Bands Mix.Residues
variable {E A V : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    {B : Assembly P A k} {z : Int} {r : Role n} {j : P.J} {b : P.B} {u : Int}
    {D : B.Draft z r j b u} {R : Request D} {l : P.L}
    {i : Fin P.copies} {o : Fin P.d} (S : R.Sweep l i o)
    {m stride : Int}

noncomputable def base := P.D*S.a+P.Y.N*o.val

def inside (x : Int) := Digit P.Y.N (x-S.base)
def atBand (p : Int) (q : Nat) (c : Int) :=
  ∃ h : q<8, S.inside (c-p) ∧ P.Y.zone ⟨q,h⟩ (c-p-S.base) ∧
    ∃ t y, R.Issued i t (c-p) y ∧ t.1=S.t

def trial (p : Int) (pm : 0<m) (pb : 0<stride) (eq : (P.m:Int)=m*stride) : Trial m stride where
  atBand := S.atBand p
  supply := by
    intro q h x
    let a := x-p-S.base
    have r : Digit (P.m:Int) (a%(P.m:Int)) :=
      Ordinary.rem (by rw [eq];exact Int.mul_pos pm pb) _
    let f : Fin P.m := ⟨(a%(P.m:Int)).toNat,by unfold Digit at r;omega⟩
    obtain ⟨t,v,y,g,tag,d,l,phase⟩ := S.provide ⟨q,h⟩ f
    refine ⟨v+p,⟨h,?_⟩,?_⟩
    · rw [Int.add_sub_cancel]
      exact ⟨d,l,t,y,g,tag⟩
    · have rz : (f.val:Int)=a%(P.m:Int) := Int.toNat_of_nonneg r.1
      have ph : (v-S.base)%(P.m:Int)=a%(P.m:Int) := phase.trans rz
      have q' := congr_add ph (show (S.base+p)%P.m=(S.base+p)%P.m from rfl)
      rw [show v-S.base+(S.base+p)=v+p by omega,
        show a+(S.base+p)=x by unfold a;omega,eq] at q'
      exact q'
  spaced := by
    rintro a b x y lt _ ⟨_,_,h,_⟩ ⟨_,_,g,_⟩
    have e := P.Y.separated (show (⟨a,_⟩:Fin 8)<⟨b,_⟩ from lt) h g
    have := product_ge pm pb
    omega

theorem choose (p : Int) (pm : 0<m) (pb : 0<stride) (eq : (P.m:Int)=m*stride)
    (crt : Coprime m stride) (ref : Int → V)
    (cuts starts : Int → Prop) (changes : Mix.Small cuts 2) (short : Mix.Small starts 2)
    (track : ∀ x y, S.inside (x-p) → S.inside (y-p) → x<y →
      ref x≠ref y → ∃ t, cuts t ∧ x<t ∧ t≤y)
    (want : V → Int) (valid : V → Int → Prop) (permit : ∀ a, ∃ v, valid a (v%stride)) :
    ∃ t x y, R.Issued i t x y ∧ t.1=S.t ∧ S.inside x ∧
      (p+x)%m=want (ref (p+x))%m ∧ valid (ref (p+x)) ((p+x)%stride) ∧
      ∀ s, starts s → ¬(s≤p+x ∧ p+x≤s+3*stride) := by
  let T := S.trial p pm pb eq
  have inBand : ∀ c, T.candidate c → S.inside (c-p) := by
    rintro c ⟨a,h,_,u,_⟩
    exact u
  obtain ⟨c,h,w,v,g⟩ := T.choose pb crt ref cuts starts changes short
    (fun x y a b => track x y (inBand x a) (inBand y b)) want valid permit
  obtain ⟨_,_,_,mem,_,t,y,l,hit⟩ := h
  refine ⟨t,c-p,y,l,hit,mem,?_⟩
  rw [show p+(c-p)=c by omega]
  exact ⟨w,v,g⟩

end GSH.Pinning.Assembly.Request.Sweep

