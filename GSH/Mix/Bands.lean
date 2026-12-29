module

public import GSH.Mix.Phases
public import GSH.Mix.Tally

@[expose] public section

/-!
The sparse position choices in §7.8, also used for P-token offsets
of §11.3 by embedding eight full intervals of length mb.
-/

set_option autoImplicit false
namespace GSH.Mix.Bands
open GSH.Mix.Residues

variable {A : Type} {m b : Int}

structure Trial (m b : Int) where
  atBand : Nat → Int → Prop
  supply : ∀ i, i<8 → ∀ r, ∃ x, atBand i x ∧ x%(m*b)=r%(m*b)
  spaced : ∀ i j x y, i<j → j<8 → atBand i x → atBand j y → x+3*b+1<y

namespace Trial
variable (p : Trial m b)
def candidate (x : Int) := ∃ i, i<8 ∧ p.atBand i x
def incident (t : Int) (i : Nat) :=
  i<8 ∧ ∃ x y, p.atBand i x ∧ p.atBand i y ∧ x<t ∧ t≤y

def obstruct (s : Int) (i : Nat) :=
  i<8 ∧ ∃ x, p.atBand i x ∧ s≤x ∧ x≤s+3*b

theorem incident_one (pos : 0<b) (t : Int) : Small (p.incident t) 1 := by
  apply Small.unique
  rintro i j ⟨hi,x,y,hx,hy,l,h⟩ ⟨hj,a,c,ha,hc,v,u⟩
  by_cases lt : i<j
  · have := p.spaced _ _ _ _ lt hj hy ha
    omega
  by_cases gt : j<i
  · have := p.spaced _ _ _ _ gt hi hc hx
    omega
  omega

theorem obstruct_one (s : Int) : Small (p.obstruct s) 1 := by
  apply Small.unique
  rintro i j ⟨hi,x,hx,l,h⟩ ⟨hj,a,ha,v,u⟩
  by_cases lt : i<j
  · have := p.spaced _ _ _ _ lt hj hx ha
    omega
  by_cases gt : j<i
  · have := p.spaced _ _ _ _ gt hi ha hx
    omega
  omega

theorem clean (pos : 0<b) (ref : Int → A) (cuts starts : Int → Prop)
    (changes : Small cuts 2) (short : Small starts 2)
    (track : ∀ x y, p.candidate x → p.candidate y → x<y →
      ref x≠ref y → ∃ t, cuts t ∧ x<t ∧ t≤y) :
    ∃ i a, i<8 ∧ ∀ x, p.atBand i x →
      ref x=a ∧ ∀ s, starts s → ¬(s≤x ∧ x≤s+3*b) := by
  have bad := changes.bind (r:=p.incident) (fun t _ => p.incident_one pos t)
  have low := short.bind (r:=p.obstruct) (fun s _ => p.obstruct_one s)
  obtain ⟨i,hi,clear⟩ := (bad.or low).avoid (List.nodup_range (n:=8)) (by simp)
  have bound := List.mem_range.mp hi
  have c : ∀ x, p.atBand i x → p.candidate x := fun x hx => ⟨i,bound,hx⟩
  have same : ∀ x y, p.atBand i x → p.atBand i y → x<y → ref x=ref y := by
    intro x y hx hy lt
    by_cases yes : ref x=ref y
    · exact yes
    obtain ⟨t,mark,l,h⟩ := track x y (c _ hx) (c _ hy) lt yes
    exact False.elim (clear (Or.inl ⟨t,mark,bound,x,y,hx,hy,l,h⟩))
  obtain ⟨y,hy,_⟩ := p.supply i bound 0
  refine ⟨i,ref y,bound,?_⟩
  intro x hx
  constructor
  · by_cases lt : x<y
    · exact same x y hx hy lt
    by_cases gt : y<x
    · exact (same y x hy hx gt).symm
    exact congrArg ref (show x=y by omega)
  · intro s hs hit
    exact clear (Or.inr ⟨s,hs,bound,x,hx,hit⟩)

/-- The residue need not correspond to a preassigned point of a band.
Select the actual fine realization only after choosing the clean band. -/
theorem choose (pos : 0<b) (crt : Coprime m b)
    (ref : Int → A) (cuts starts : Int → Prop)
    (changes : Small cuts 2) (short : Small starts 2)
    (track : ∀ x y, p.candidate x → p.candidate y → x<y →
      ref x≠ref y → ∃ t, cuts t ∧ x<t ∧ t≤y)
    (want : A → Int) (valid : A → Int → Prop)
    (allowed : ∀ a, ∃ r, valid a (r%b)) :
    ∃ x, p.candidate x ∧ x%m=want (ref x)%m ∧ valid (ref x) (x%b) ∧
      ∀ s, starts s → ¬(s≤x ∧ x≤s+3*b) := by
  obtain ⟨i,a,hi,usable⟩ := p.clean pos ref cuts starts changes short track
  obtain ⟨y,ok⟩ := allowed a
  obtain ⟨z,z1,z2⟩ := crt.crt (want a) y
  obtain ⟨x,hx,eq⟩ := p.supply i hi z
  obtain ⟨same,safe⟩ := usable _ hx
  refine ⟨x,⟨i,hi,hx⟩,?_,?_,safe⟩
  · rw [same]
    exact (down eq (Int.dvd_mul_right m b)).trans z1
  · rw [same,(down eq (Int.dvd_mul_left m b)).trans z2]
    exact ok

end Trial


def tokenBand (L m b : Int) (i : Nat) (x : Int) :=
  L+10*i*(m*b) ≤ x ∧ x<L+10*i*(m*b)+m*b

theorem product_ge (pm : 0<m) (pb : 0<b) : b≤m*b := by
  have := Int.mul_le_mul_of_nonneg_right (show 1≤m by omega) (Int.le_of_lt pb)
  omega

def token (L : Int) (pm : 0<m) (pb : 0<b) : Trial m b where
  atBand := tokenBand L m b
  supply := by
    intro i _ r
    obtain ⟨x,lo,hi,eq⟩ := in_band (Int.mul_pos pm pb) (L+10*i*(m*b)) r
    exact ⟨x,⟨lo,hi⟩,eq⟩
  spaced := by
    intro i j x y lt _ ix jy
    unfold tokenBand at ix jy
    have := product_ge pm pb
    have h := Int.mul_le_mul_of_nonneg_right (show 10*(i:Int)+10≤10*j by omega)
      (show 0≤m*b by omega)
    rw [Int.add_mul] at h
    omega

theorem token_range {L x : Int} {pm : 0<m} {pb : 0<b}
    (ok : (token L pm pb).candidate x) : L≤x ∧ x<L+1000*(m*b) := by
  obtain ⟨i,bound,hx⟩ := ok
  change tokenBand L m b i x at hx
  unfold tokenBand at hx
  have pos := Int.le_of_lt (Int.mul_pos pm pb)
  have lo := Int.mul_nonneg (show 0≤10*(i:Int) by omega) pos
  have hi := Int.mul_le_mul_of_nonneg_right (show 10*(i:Int)≤70 by omega) pos
  omega

theorem allowed_right (pos : 0<m) (gap : m+1<b) (ref : Int) :
    ∃ r, m<(ref-(r%b))%b := by
  refine ⟨ref-(m+1),?_⟩
  rw [Int.sub_emod,Int.emod_emod,← Int.sub_emod]
  rw [show ref-(ref-(m+1))=m+1 by omega,Int.emod_eq_of_lt (by omega) gap]
  omega

end GSH.Mix.Bands
