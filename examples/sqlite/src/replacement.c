static void lengthFunc(
  sqlite3_context *context,
  int argc,
  sqlite3_value **argv
){
  assert( argc==1 );
  UNUSED_PARAMETER(argc);
  switch( sqlite3_value_type(argv[0]) ){
    case SQLITE_BLOB:
    case SQLITE_INTEGER:
    case SQLITE_FLOAT: {
      sqlite3_result_int(context, sqlite3_value_bytes(argv[0]));
      break;
    }
    case SQLITE_TEXT: {
      const unsigned char *z = sqlite3_value_text(argv[0]);
      const unsigned char *z0;
      if( z==0 ) return;
      /* After successful UTF-8 conversion, n excludes the trailing NUL. */
      if( argv[0]->n>=16 ){
        sqlite3_result_int(context, clean_length(z,argv[0]->n));
        break;
      }
      z0 = z;
      while( 1 /*exit-by-break*/ ){
                      /*  vvvvvv----  See tag-20260418-01 */
        if( (u8)(z[0]-1)<(0x80-1) ){
          z++;
        }else if( z[0]==0 ){
          break;
        }else{
          z++;
          while( (z[0]&0xc0)==0x80 ){ z++; z0++; }
        }
      }
      sqlite3_result_int(context, (int)(z-z0));
      break;
    }
    default: {
      sqlite3_result_null(context);
      break;
    }
  }
}
