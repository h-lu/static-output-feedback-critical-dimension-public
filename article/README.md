# Real static output-feedback stabilizability at the critical dimension

Two- and three-channel classifications and even channel pairs  
Haibo Lu · Shanghai Institute of Technology · 27 December 2026

## Build the English article

Use a fresh directory for the unpacked archive. From the directory containing this file, run

~~~sh
sha256sum --check checks/SOURCE.sha256
sh build.sh
~~~

The PDF is build/main.pdf. The main file is manuscript/main.tex. Both diagrams are drawn directly by manuscript/roadmap.tex and manuscript/chart-limits.tex. Table 1 is in manuscript/four.tex. The bibliography is part of the source. No artwork downloads, bibliography service, shell escape, experimental data or computation of witnesses is needed.

The reference build uses pdfTeX 1.40.28 from TeX Live 2025/Debian, LaTeX2e 2025-11-01, Latin Modern, AMS packages, mathtools, booktabs, microtype, xcolor, geometry, PGF/TikZ with the arrows.meta library, and hyperref. The script uses a POSIX shell, cmp, grep and sha256sum. It makes three passes and checks convergence of the auxiliary and outline files. The source date is fixed at 1798344785 UTC seconds since the Unix epoch, and the optional path-dependent PDF trailer identifier is omitted. Different engines, package versions and fonts can affect line breaks or PDF bytes.

Expected SHA-256 of build/main.pdf in that environment

~~~text
df142dda6f728e927669cc72acc79e63a7f3ea77d43587ca582cb6c8275117ac
~~~
