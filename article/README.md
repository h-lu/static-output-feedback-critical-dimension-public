# Reproduce the complete classification manuscript

The source contains all 24 TeX files, the bibliography, Table 1, and the TikZ diagram in Figure 1. Appendix A supplies exact rational construction parameters for the general proof.

From this directory:

~~~sh
sha256sum --check checks/SOURCE.sha256
sh build.sh
~~~

The result is `build/main.pdf`. Use pdfTeX 1.40.28 (TeX Live 2025/Debian), Latin Modern, AMS math packages, mathtools, booktabs, microtype, xcolor, geometry, PGF/TikZ with arrows.meta, and hyperref. No shell escape or external data is used. The fixed source date is 1798383600 UTC seconds since the Unix epoch. The reference final PDF SHA-256 is `0e2fa759418caf6aa67320277cbf15c76cb2c4e3c3ecd11b6fea7465f43272de`. Toolchain/font differences may affect PDF bytes.
