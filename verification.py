"""CYRILUMI · Discrépance extrême. Python 3.10+, bibliothèque standard.
Exécuter avec python verification.py. Aucun téléchargement, aucun fichier écrit.
"""
from fractions import Fraction as F
from math import isqrt, prod

CASES = [4, 6, 8, 9, 10, 12, 15, 16, 18, 21, 22, 24, 30, 36, 40, 120]


def require(test, n):
    if not test:
        raise ArithmeticError(f"Vérification en échec pour n={n}")


def primes_up_to(n):
    return [p for p in range(2, n + 1)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def by_intervals(n):
    """Méthode 1. Toutes les paires d'extrémités de la liste, en fractions."""
    x = sorted(F(n % p, p) for p in primes_up_to(isqrt(n)))
    k = len(x)
    # Sur la droite, le supremum de l'excès positif est atteint en limite
    # sur un bloc de rangs. On inclut aussi le déficit (complément circulaire).
    excess = max(F(j-i+1, k) - (x[j]-x[i]) for i in range(k) for j in range(i,k))
    deficit = max((x[j]-x[i]) - F(j-i-1, k)
                  for i in range(k) for j in range(i+1,k)) if k > 1 else F(0)
    d = max(excess,deficit)
    c = sum(x)/k
    b = F(1,2) - sum(max(F(0),F(j,k)-d) for j in range(1,k+1))/k
    return c,d,b


def width(row, unit):
    # row[i] = K * unit * x_(i+1), numérotation depuis 0.
    left = [i*unit-t for i,t in enumerate(row)]
    return max(left)+unit-min(left)


def check(limit=10000):
    """Méthode 2. Grille entière et extrema de rang. Vérifie aussi les témoins."""
    primes = primes_up_to(isqrt(limit))
    hits, direct_hits = [], []
    for n in range(4,limit+1):
        ps = [p for p in primes if p*p<=n]
        k,Q = len(ps),prod(ps)
        row = sorted(k*(n%p)*(Q//p) for p in ps)
        a = width(row,Q)
        witness = [max(0,j*Q-a) for j in range(1,k+1)]
        S,T,cap = sum(row),sum(witness),k*k*Q
        require(Q<=a<=k*Q and T<=S and T<cap-S,n)
        require(cap-2*T<=2*k*a-k*Q,n)
        require(width(witness,Q)==a and 0<=witness[0]<=witness[-1]<k*Q,n)
        same = abs(2*S-cap)==cap-2*T
        require(same==(row==witness),n)
        require(same==((row[-1]<=Q if k>1 else row[-1]==0) and all(t==0 for t in row[:-1])),n)
        if same:
            hits.append(n)
        if n<=120:
            c,d,b = by_intervals(n)
            require((c,d,b)==(F(S,cap),F(a,k*Q),F(cap-2*T,2*cap)),n)
            if abs(c-F(1,2))==b:
                direct_hits.append(n)
            if n in (49,120):
                print(f"n={n}   K={k}   C={c}   D={d}   B={b}   écart={abs(c-F(1,2))}")
    require(hits==CASES==direct_hits,"liste finale")
    print("Égalités :",", ".join(map(str,hits)))
    print("Double calcul exact sur les 117 entiers de 4 à 120.")
    print(f"Calcul sur grille entière validé pour {limit-3} entiers, de 4 à {limit}.")
    print("L'exclusion de tous les n >= 121 est démontrée dans README.md.")


if __name__ == "__main__":
    check()
