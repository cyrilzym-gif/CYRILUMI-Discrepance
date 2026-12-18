# CYRILUMI · Discrépance et moyenne des restes

## Après 120 · 18 décembre 2026

[Lire la deuxième note (PDF, 6 pages)](CYRILUMI_Apres_120.pdf) · [Télécharger le dossier de vérification (ZIP)](CYRILUMI_Apres_120_controles.zip)

Pour les restes normalisés étudiés ici, nous proposons une correction de la borne de l’écart de la moyenne à ½. La preuve élémentaire donne une amélioration stricte dès 121. Sur les **999 880 entiers de 121 à 1 000 000**, le rapport entre l’écart observé et la borne initiale atteint son maximum uniquement pour **126**, avec **203/209** (97,13 %). Sur cette même plage, la borne corrigée est atteinte 33 fois, la dernière pour 4 071.

Les contrôles en Lean 4.33.1 portent sur des lemmes intermédiaires. L’argument asymptotique des pages 4 et 5 est proposé à la relecture. La possibilité que le rapport s’approche arbitrairement de 1 reste ouverte. Le dossier contient les preuves, les scripts Python, les sources Lean et les journaux des contrôles.

Les contributions de Cyril Szymanski et des outils d’IA sont détaillées page 6. Cette étude indépendante prolonge la première note sans revendiquer de priorité ni d’approbation par l’auteur de la Théorie primoriale.

## Première note · Borne initiale et 16 cas d’égalité

**Note de travail · 17 décembre 2026 · v1.0**

**Cyril Szymanski — Fondateur et directeur du projet de recherche indépendant CYRILUMI**

Complément indépendant au [chapitre 5, lemme CH05.LEM001, équation (2)](https://github.com/IdrissAberkane/Primorial_Theory/blob/34dee9f18f1e08aaf6a1e169b39404620d048562/Chapters/CH05.md#L69-L93) de la [Théorie primoriale v0.1](https://github.com/IdrissAberkane/Primorial_Theory/releases/tag/v0.1) d’Idriss J. Aberkane.

Pour un entier $n\ge4$, on divise $n$ par chaque nombre premier $p\le\sqrt n$ et on rapporte chaque reste à son diviseur. On obtient une liste de fractions entre 0 inclus et 1 exclu. Jusqu’où leur moyenne peut-elle s’écarter de $1/2$ si l’on connaît la longueur de la liste et sa discrépance, c’est-à-dire son plus grand écart à la répartition uniforme sur un intervalle ?

**Résultat.** La borne finie établie ci-dessous est optimale parmi les listes générales avec répétitions. Sur les listes de restes définies ci-dessus, elle est atteinte pour exactement 16 entiers. Le dernier est **120**. La preuve tient en trois étapes et permet de vérifier tous les cas à la main.

> **English abstract.** We derive a sharp finite bound for the distance between the mean of equally weighted points in $[0,1)$ and $1/2$, given their number and extreme interval discrepancy. For the normalized residues of an integer $n\ge4$ over all primes $p\le\sqrt n$, equality holds at exactly 16 integers, the last being 120. We give an elementary proof, Lean checks of the rank inequalities and equality profile on an integer grid, and exact Python tests. No priority claim is made.

| Exemple | Longueur $K$ | Moyenne $C$ | Borne $D$ du lemme | Borne $B$ ci-dessous | Écart observé |
|---|---:|---:|---:|---:|---:|
| $n=49$ | 4 | 49/120 | 1/3 | 3/16 | 11/120 |
| $n=120$ | 4 | 1/28 | 6/7 | 13/28 | 13/28 |

Pour 49, le plafond garanti baisse de 43,75 %. L’écart mesuré reste le même. Pour 120, les fractions ordonnées sont $0,0,0,1/7$. La borne coïncide avec l’écart mesuré.

## 1. Une borne finie et son cas d’égalité

Soit $K\ge1$ et $0\le x_1\le\cdots\le x_K<1$. Chaque terme a le poids $1/K$. On conserve les répétitions. On note $C$ la moyenne et $D$ la discrépance extrême normalisée sur **tous** les intervalles réels semi-ouverts.

Pour chaque intervalle [u, v) contenu dans [0, 1), on divise le nombre de points qu’il contient par K. On soustrait sa longueur v − u et on prend la valeur absolue. D est la borne supérieure de ces écarts.

La formule de rang du lemme de départ donne

$$
H=\max_i(i-Kx_i),\quad L=\min_i(i-1-Kx_i),\quad A=KD=H-L.
$$

En effet, l’erreur de comptage cumulée décroît entre deux valeurs et saute à chaque observation. Sa plus grande variation vaut la différence entre les extrêmes après et avant les sauts. En cas d’égalité entre plusieurs observations, le premier et le dernier rang du groupe donnent les bons extrêmes. On a $1\le A\le K$ car les deux erreurs d’un même rang diffèrent de 1 et $D\le1$.

Écrivons $(t)_+=\max(0,t)$. Alors

$$
\boxed{\,|C-1/2|\le B(K,D)=\frac12-\frac1{K^2}\sum_{j=1}^K(j-KD)_+\le D-\frac1{2K}.\,}
$$

**Preuve.** Le premier rang implique $L\le0$, le dernier $H>0$. Ainsi $H\le A$ et $L\ge-A$. Il vient à chaque rang

$$
Kx_i\ge(i-A)_+,\qquad K(1-x_i)\ge(K+1-i-A)_+.
$$

Après sommation et inversion des rangs dans la deuxième somme, $K^2C$ et $K^2(1-C)$ sont tous deux minorés par la même somme. Cela donne la première inégalité. Remplacer $(j-A)_+$ par $j-A$ dans la somme donne la seconde.

**Égalité.** Au dernier rang, $K(1-x_K)>0=(1-A)_+$. L’égalité est donc exclue du côté des grandes moyennes. Du côté des petites moyennes, elle a lieu si et seulement si tous les rangs réalisent leur minimum, soit

$$
x_i=\frac{(i-A)_+}{K}\quad(1\le i\le K).
$$

Pour tout $A\in[1,K]$, cette liste appartient à $[0,1)$ et vérifie $i-Kx_i=\min(i,A)$. Elle donne $H=A$, $L=0$, donc la discrépance prescrite $A/K$. L’exemple prouve l’optimalité pour les listes générales à $K,D$ fixés.

## 2. Pourquoi au plus un reste peut être positif

Revenons aux fractions $(n\bmod p)/p$ pour tous les premiers $p\le\sqrt n$, avec la racine incluse lorsqu’elle est première. Une fraction non nulle a pour dénominateur réduit son premier $p$.

Supposons l’égalité. D’après le profil précédent, la première fraction positive vaut au plus $1/K$ et chaque pas entre deux fractions positives successives vaut exactement $1/K$.

S’il existe deux fractions positives, écrivons les deux premières $a/p<b/q$. Les premiers $p$ et $q$ sont distincts et les numérateurs sont strictement compris entre zéro et leur dénominateur. Alors

$$
\frac1K=\frac bq-\frac ap=\frac{bp-aq}{pq}.
$$

Le numérateur ne s’annule ni modulo $p$ ni modulo $q$. Le dénominateur réduit est donc $pq$, d’où $K=pq$. Or $a/p\ge1/p>1/(pq)=1/K$, contradiction.

Ainsi **au plus une fraction est positive**. Pour $K\ge2$, la condition exacte est que tous les termes soient nuls, sauf éventuellement le dernier qui doit être au plus $1/K$. Réciproquement, pour une telle liste $(0,\ldots,0,t)$, les rangs donnent $L=0$ et $H=K-Kt$, ce qui reproduit le profil d’égalité. Pour $K=1$, seul le terme nul convient.

## 3. Pourquoi 120 est le dernier cas

Notons $p_j$ le $j$-ième nombre premier et $P_j=p_1\cdots p_j$. Si l’égalité est atteinte, au moins $K-1$ des premiers retenus divisent $n$. Leur produit divise $n$ et vaut au moins $P_{K-1}$. Par définition de $K$,

$$
P_{K-1}\le n<p_{K+1}^2.
$$

C’est impossible pour $K\ge5$. En effet $P_4=210>13^2=p_6^2$. En passant de $K$ à $K+1$, le membre de gauche est multiplié par $p_K\ge11$, et le carré du membre de droite par un facteur strictement inférieur à 4, selon le postulat de Bertrand. L’inégalité stricte se propage par récurrence. Dès $n=11^2=121$, on a $K\ge5$.

Il reste les quatre plages suivantes. Si le seul reste positif est associé à $p$, le nombre doit être multiple de tous les autres premiers de la liste et le reste doit être au plus $\lfloor p/K\rfloor$.

| $K$ | Plage de $n$ | Critère élémentaire | Entiers donnant l’égalité |
|---:|---|---|---|
| 1 | 4 à 8 | $n$ pair | 4, 6, 8 |
| 2 | 9 à 24 | $n$ congru à 0, 3 ou 4 modulo 6 | 9, 10, 12, 15, 16, 18, 21, 22, 24 |
| 3 | 25 à 48 | Multiple de 30, ou multiple de 10 de reste 1 modulo 3, ou multiple de 6 de reste 1 modulo 5 | 30, 36, 40 |
| 4 | 49 à 120 | Multiple de 210, ou multiple de 42 de reste 1 modulo 5, ou multiple de 30 de reste 1 modulo 7 | 120 |

Les 16 cas se rapportent à la borne $B$, avec les conventions précisées ici. Le résultat ne modifie pas le taux asymptotique étudié au chapitre 5. Il n’implique aucune résolution des grandes conjectures évoquées dans le livre.

## Reproduire les vérifications

Les [sources Lean](BorneCentre.lean) et le [script Python](verification.py) fonctionnent sans dépendance externe à leurs bibliothèques standard. Ouvrir un terminal à la racine du dépôt.

```sh
lean -j2 -DwarningAsError=true BorneCentre.lean
python -X utf8 verification.py
```

- **Lean 4.33.1 et Std.** Avec un dénominateur commun $Q$, on encode $x_i$ par $KQx_i$. Les indices Lean commencent à 0. À partir des inégalités de rang, `absCentre` et `gain` établissent les deux bornes après multiplication par $2K^2Q$. La nécessité du profil d’égalité se trouve dans `equalityProfile`. Les lemmes `witness`, `witnessOrder` et `witnessEnds` contrôlent les propriétés de la liste témoin. La formule reliant les intervalles aux rangs, le raisonnement sur les réels et les étapes arithmétiques des sections 2 et 3 sont démontrés dans cette note. Leur formalisation intégrale reste hors du périmètre du fichier Lean.
- **Python 3.10 ou plus récent.** Deux calculs exacts, l’un par intervalles et l’autre par rangs, sont comparés sur les 117 entiers de 4 à 120. Le second contrôle se poursuit jusqu’à 10 000. [Sortie attendue](resultats.txt). Le raisonnement de la section 3 couvre tous les entiers suivants.

## Repères bibliographiques et attribution

- Idriss J. Aberkane, [*Primorial Theory*, v0.1](https://github.com/IdrissAberkane/Primorial_Theory/releases/tag/v0.1), 16 décembre 2026. Lemme CH05.LEM001, équation (2), révision `34dee9f`. Sa majoration $|C-1/2|\le D$ est le point de départ de cette note.
- Henri Faure, [*Van der Corput sequences towards general (0,1)-sequences in base b*](https://www.numdam.org/item/JTNB_2007__19_1_125_0.pdf#page=4), 2007, p. 127. La décomposition de la discrépance extrême y est donnée en nombres de points. Ici elle est divisée par $K$.
- My Phan, Philip Thomas et Erik Learned-Miller, [*Towards Practical Mean Bounds for Small Samples*](https://proceedings.mlr.press/v139/phan21a/phan21a.pdf#page=8), ICML 2021, section 4.2, équation (51). Le profil $(i/K-\beta)_+$ y apparaît dans la méthode d’Anderson pour les bornes de confiance. La présente question porte sur une liste déterministe et sa discrépance observée.
- [*Bertrand’s Postulate*](https://math.stanford.edu/~ksound/Math155W10/Bertrand.pdf), notes de Stanford, pour l’existence d’un premier strictement entre $m$ et $2m$ dès $m\ge2$.

## Contributions

**Direction de CYRILUMI.** Cyril Szymanski contribue à formuler les questions de recherche, propose des pistes et coordonne les travaux. Dans l’[étude sur Riemann](https://doi.org/10.5281/zenodo.24564850), il a proposé de reconstruire le raisonnement à rebours pour vérifier l’enchaînement des étapes.

**Étude de la discrépance.** Cyril Szymanski a sélectionné la Théorie primoriale d’Idriss J. Aberkane, lancé cette étude et demandé que les résultats soient rendus publics et discutés avec l’auteur.

**Travail réalisé avec l’IA.** ChatGPT et Codex (OpenAI) ont effectué la recherche bibliographique complémentaire, formulé la borne et construit la démonstration des 16 cas d’égalité. Ils ont rédigé la note, produit le code et exécuté les contrôles.

Cette note est ouverte à la relecture, sans revendication de priorité scientifique. Les références antérieures ou corrections sont les bienvenues dans les *Issues* du dépôt.
