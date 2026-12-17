import Std

/- CYRILUMI | 17 décembre 2026 | Complément de lecture de CH05.LEM001.
   On travaille sur une grille entière. Au rang i (numéroté depuis 0),
   f i = K Q x_(i+1). Les deux erreurs sont i Q - f i et (i+1) Q - f i.
   On suppose un encadrement de ces erreurs, sans hypothèse sur les premiers.
   Lean 4.33.1 et Std. -/
namespace Cyrilumi

def tot : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => tot n f + f n

theorem mono (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    tot n f ≤ tot n g := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    have u := ih (fun i hi => h i (by omega))
    have v := h n (by omega)
    simp only [tot]
    omega

theorem compl_sum (n : Nat) (b : Int) (f : Nat → Int) :
    tot n (fun i => b - f i) = (n : Int) * b - tot n f := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    simp only [tot, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem head_sum (n : Nat) (f : Nat → Int) :
    tot (n+1) f = f 0 + tot n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    change tot (n+1) f + f (n+1) = _
    rw [ih]
    simp only [tot, Int.add_assoc]

theorem rev_sum (n : Nat) (g : Int → Int) :
    tot n (fun i => g ((n : Int) - i)) =
    tot n (fun i => g ((i : Int) + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [head_sum]
    have r : (fun i : Nat => g (((n+1 : Nat) : Int) - ((i+1 : Nat) : Int))) =
        (fun i : Nat => g ((n : Int) - i)) := by
      funext i
      congr 1
      omega
    rw [r, ih]
    simp only [tot, Int.natCast_succ, Int.natCast_zero, Int.sub_zero]
    omega

def floorRow (q a : Int) (i : Nat) : Int := max 0 (((i : Int) + 1) * q - a)

/-- Encadrement de la somme des deux côtés par la même pénalité. -/
theorem finiteCentre (k : Nat) (q lo hi : Int) (f : Nat → Int)
    (low : lo ≤ 0) (high : 0 ≤ hi)
    (box : ∀ i, i < k → 0 ≤ f i ∧ f i ≤ (k : Int) * q)
    (left : ∀ i, i < k → lo ≤ (i : Int) * q - f i)
    (right : ∀ i, i < k → ((i : Int) + 1) * q - f i ≤ hi) :
    tot k (floorRow q (hi-lo)) ≤ tot k f ∧
    tot k (floorRow q (hi-lo)) ≤ (k : Int) * ((k : Int) * q) - tot k f := by
  constructor
  · apply mono
    intro i h
    have := box i h
    have := right i h
    unfold floorRow
    omega
  · rw [← compl_sum k ((k : Int) * q) f]
    change tot k (fun i => max 0 (((i : Int) + 1) * q - (hi-lo))) ≤ _
    rw [← rev_sum k (fun j => max 0 (j * q - (hi-lo)))]
    apply mono
    intro i h
    have := box i h
    have := left i h
    rw [Int.sub_mul]
    omega

/-- Pour Q ≤ a ≤ K Q, la liste témoin est dans la boîte et ses écarts
    sont encadrés par 0 et a. Sa somme atteint la borne par définition. -/
theorem witness (k : Nat) (q a : Int) (hq : 0 < q) (h : q ≤ a) (i : Nat) (u : i < k) :
    0 ≤ floorRow q a i ∧ floorRow q a i < (k : Int) * q ∧
    0 ≤ (i : Int) * q - floorRow q a i ∧
    ((i : Int) + 1) * q - floorRow q a i ≤ a := by
  have t : 0 ≤ (i : Int) * q := Int.mul_nonneg (by omega) (by omega)
  have v : (i : Int) * q < (k : Int) * q := Int.mul_lt_mul_of_pos_right (by omega) hq
  unfold floorRow
  rw [Int.add_mul, Int.one_mul]
  omega

theorem witnessEnds (n : Nat) (q a : Int) (h : q ≤ a) (upper : a ≤ ((n : Int)+1)*q) :
    (0 : Int)*q - floorRow q a 0 = 0 ∧
    ((n : Int)+1)*q - floorRow q a n = a := by
  unfold floorRow
  simp only [Int.natCast_zero, Int.zero_mul, Int.zero_add, Int.one_mul]
  omega

/-- Élimination des hypothèses de signe par les premier et dernier rangs.
    Le résultat final est en entiers, multiplié par 2 K² Q. -/
theorem absCentre (k : Nat) (hk : 0 < k) (q lo hi : Int) (f : Nat → Int)
    (box : ∀ i, i < k → 0 ≤ f i ∧ f i ≤ (k : Int) * q)
    (left : ∀ i, i < k → lo ≤ (i : Int) * q - f i)
    (right : ∀ i, i < k → ((i : Int) + 1) * q - f i ≤ hi) :
    (2 * tot k f - (k : Int) * ((k : Int) * q)).natAbs ≤
      (k : Int) * ((k : Int) * q) - 2 * tot k (floorRow q (hi-lo)) := by
  have low : lo ≤ 0 := by
    have a := (box 0 hk).1
    have b := left 0 hk
    simp only [Int.natCast_zero, Int.zero_mul] at b
    omega
  have high : 0 ≤ hi := by
    have a := (box (k-1) (by omega)).2
    have b := right (k-1) (by omega)
    rw [show ((k-1 : Nat) : Int)+1 = (k : Int) by omega] at b
    omega
  have p := finiteCentre k q lo hi f low high box left right
  omega

theorem rawSum (k : Nat) (q a : Int) :
    2 * tot k (fun i => ((i : Int)+1)*q - a) =
      (k : Int) * (((k : Int)+1)*q - 2*a) := by
  induction k with
  | zero => simp [tot]
  | succ k ih =>
    simp only [tot, Int.natCast_succ]
    grind

/-- La borne est au plus D − 1/(2K), après la même mise à l'échelle. -/
theorem gain (k : Nat) (q a : Int) :
    (k : Int)*((k : Int)*q) - 2 * tot k (floorRow q a) ≤
      2 * (k : Int) * a - (k : Int) * q := by
  have b := mono k (fun i => ((i : Int)+1)*q-a) (floorRow q a) (by
    intro i hi
    unfold floorRow
    omega)
  have e := rawSum k q a
  grind

theorem witnessOrder (q a : Int) (hq : 0 < q) (i j : Nat) (u : i ≤ j) :
    floorRow q a i ≤ floorRow q a j := by
  have h := Int.mul_le_mul_of_nonneg_right
      (show (i : Int) + 1 ≤ (j : Int) + 1 by omega) (show 0 ≤ q by omega)
  unfold floorRow
  omega

/-- Égalité dans une somme de minorations, rang par rang. -/
theorem eqOfTot (k : Nat) (f g : Nat → Int)
    (bound : ∀ i, i < k → f i ≤ g i) (s : tot k f = tot k g) :
    ∀ i, i < k → f i = g i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    have u : ∀ i, i < k → f i ≤ g i := fun i i0 => bound i (by omega)
    have v := mono k f g u
    have w := bound k (by omega)
    simp only [tot] at s
    intro i hi
    by_cases h : i = k
    · subst i
      omega
    · exact ih u (by omega) i (by omega)

/-- Dans [0,1[, l'égalité en valeur absolue impose la liste témoin.
    Les extrêmes de rang peuvent être remplacés par des bornes plus larges. -/
theorem equalityProfile (k : Nat) (hk : 0 < k) (q lo hi : Int) (f : Nat → Int)
    (box : ∀ i, i < k → 0 ≤ f i ∧ f i < (k : Int) * q)
    (left : ∀ i, i < k → lo ≤ (i : Int) * q - f i)
    (right : ∀ i, i < k → ((i : Int) + 1) * q - f i ≤ hi)
    (eq : ((2 * tot k f - (k : Int) * ((k : Int) * q)).natAbs : Int) =
      (k : Int) * ((k : Int) * q) - 2 * tot k (floorRow q (hi-lo))) :
    ∀ i, i < k → f i = floorRow q (hi-lo) i := by
  have b := left 0 hk
  have c := right 0 hk
  have e := (box 0 hk).1
  simp only [Int.natCast_zero, Int.zero_mul, Int.zero_add, Int.one_mul] at b c
  have low : lo ≤ 0 := by omega
  have width : q ≤ hi - lo := by omega
  have high : 0 < hi := by
    have v := (box (k-1) (by omega)).2
    have w := right (k-1) (by omega)
    rw [show ((k-1 : Nat) : Int)+1 = (k : Int) by omega] at w
    omega
  let g := fun i : Nat => max 0 (((k : Int)-i)*q-(hi-lo))
  let t := fun i : Nat => (k : Int)*q-f i
  have m : ∀ i, i < k → g i ≤ t i := by
    intro i h
    have v := box i h
    have w := left i h
    dsimp [g,t]
    rw [Int.sub_mul]
    omega
  have strict : tot k g < tot k t := by
    have hh := mono k g t m
    apply Classical.byContradiction
    intro h
    have last := eqOfTot k g t m (by omega) (k-1) (by omega)
    dsimp [g,t] at last
    rw [show (k : Int) - ((k-1 : Nat) : Int) = 1 by omega, Int.one_mul] at last
    have v := box (k-1) (by omega)
    omega
  have r : tot k g = tot k (floorRow q (hi-lo)) :=
    rev_sum k (fun j => max 0 (j*q-(hi-lo)))
  have d : tot k t = (k : Int)*((k : Int)*q) - tot k f :=
    compl_sum k ((k : Int)*q) f
  have a : ∀ i, i < k → floorRow q (hi-lo) i ≤ f i := by
    intro i h
    have v := box i h
    have w := right i h
    unfold floorRow
    omega
  have v := mono k _ _ a
  have u : tot k (floorRow q (hi-lo)) = tot k f := by omega
  exact fun i h => (eqOfTot k _ _ a u i h).symm

#print axioms equalityProfile
#print axioms absCentre
#print axioms gain
#print axioms witnessOrder
#print axioms finiteCentre
#print axioms witness
#print axioms witnessEnds
end Cyrilumi
