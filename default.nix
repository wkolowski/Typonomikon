{ pkgs ? import <nixpkgs> {} }:

let
  all-manual = pkgs.stdenv.mkDerivation
  {
    name = "Typonomikon";

    src = with pkgs.lib.fileset; toSource
    {
      root = ./.;

      fileset = unions
      [
        ./build.sh
        (fileFilter (f: f.hasExt "v") ./book)
        (fileFilter (f: f.hasExt "v") ./code)
        ./assets
        (fileFilter (f: f.hasExt "dot") ./txt)
      ];
    };

    enableParallelBuilding = true;

    nativeBuildInputs = with pkgs;
    [
      coq_8_20
      graphviz
      (texliveSmall.withPackages (ps: with ps;
      [
          # Build tool.
          latexmk
          babel-polish
          babel-greek
          lh              # OT4 font encoding for Polish
          cm-super
          pdfpages
          preprint
          polski
          textgreek
          greek-fontenc
          greek-inputenc
          cbfonts
          underscore
          geometry
      ]))
    ];

    buildPhase =
    ''
      patchShebangs build.sh
      ./build.sh
    '';

    installPhase =
    ''
      mkdir -p $out
      cp -r docs tex $out/
    '';

    /*installPhase =
    ''
      INSTALLPATH=$out/lib/coq/${coq.coq-version}/user-contrib/Typonomikon

      mkdir -p $INSTALLPATH

      find . -name "*.v" -o -name "*.vo" -o -name "*.glob" | xargs cp --parents -t $INSTALLPATH/
    '';*/
  };

  /*coq-book = pkgs.stdenv.mkDerivation
  {
    name = "Typonomikon";

    src = pkgs.lib.cleanSource ./book;

    enableParallelBuilding = true;

    nativeBuildInputs =
    [
      coq
    ];

    buildPhase =
    ''
      patchShebangs build.sh
      ./build.sh
    '';

    installPhase =
    ''
      INSTALLPATH=$out/lib/coq/${coq.coq-version}/user-contrib/Typonomikon

      mkdir -p $INSTALLPATH

      find . -name "*.v" -o -name "*.vo" -o -name "*.glob" | xargs cp --parents -t $INSTALLPATH/
    '';
  };

  coq-code = udnefined;

  extras = undefined;

  html = undefined;

  pdf = pkgs.stdenv.mkDerivation
  {
    name = "Typonomikon";

    src = pkgs.lib.cleanSource ./.;

    nativeBuildInputs = with pkgs;
    [
      (texlive.combine
      {
        inherit (texlive)
          scheme-small

          # Build tool.
          latexmk
          babel-polish
          lh              # OT4 font encoding for Polish
          cm-super
          polski

          ;
      })
    ];

    buildPhase =
    ''
      patchShebangs build.sh
      ./build.sh
    '';

    installPhase =
    ''
      INSTALLPATH=$out/share/pdf/

      mkdir -p $INSTALLPATH
      cp *.pdf $INSTALLPATH/
    '';
  }

  all = pkgs.symlinkJoin
  {
    name = "Typonomikon";

    paths =
    [
      coq-book
      coq-code
      extras
      html
      pdf
    ];
  };*/
in

{
  #inherit all-manual coq-book coq-code extras html pdf all;

  #default = all;

  inherit all-manual;

  default = all-manual;
}
